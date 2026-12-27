/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Multilinear.Pairing
public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.Topology.Algebra.Module.Multilinear.Symmetrize
import TauCeti.Geometry.Lie.Tangent.BlockDiagonal
import TauCeti.Geometry.Lie.Tangent.Differential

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
symmetrizing the tensor product of the polarizations. More generally, polynomials with values in
`W₁` and `W₂` multiply along a bilinear map `W₁ × W₂ → W₃`
(`TauCeti.Lie.invariantPolynomialPair`). Invariant polynomials pull back along Lie group
homomorphisms (`TauCeti.Lie.invariantPolynomialComap`), functorially and compatibly with products.
They also compose with linear maps of their values (`TauCeti.Lie.invariantPolynomialMapCoeff`),
functorially, and compatibly with pullback and with products
(`TauCeti.Lie.invariantPolynomialMapCoeff_invariantPolynomialPair`).
A representation `ρ : G → A` in a normed algebra, such as the matrices, and a trace `τ` on `A` give
the invariant polynomials `X ↦ τ((dρ X)^k)` (`TauCeti.Lie.traceInvariantPolynomial`). For `k = 2`
the polarization is `(X, Y) ↦ τ(dρ X * dρ Y)`
(`TauCeti.Lie.traceInvariantPolynomial_two_apply`).

## Main definitions

* `TauCeti.Lie.invariantPolynomials I G W k`: the `Ad`-invariant symmetric continuous `k`-linear
  maps on the Lie algebra with values in `W`.
* `TauCeti.Lie.invariantPolynomialComap φ`: pullback along a homomorphism `φ`.
* `TauCeti.Lie.invariantPolynomialMapCoeff L`: composition with a linear map `L` of the values.
* `TauCeti.Lie.invariantPolynomialPair μ f g`: the product along a pairing `μ` of the values,
  bilinear in `f` and `g`.
* `TauCeti.Lie.invariantPolynomialMul f g`: the product of scalar-valued polynomials, bilinear in
  `f` and `g`.
* `TauCeti.Lie.traceInvariantPolynomial ρ τ k`: the polynomial `X ↦ τ((dρ X)^k)`.

## Main results

* `TauCeti.Lie.invariantPolynomials_ext`: polarization.
* `TauCeti.Lie.invariantPolynomialComap_traceInvariantPolynomial`: the pullback of `X ↦ τ((dρ X)^k)`
  along `φ` is the trace polynomial of `ρ ∘ φ`.
* `TauCeti.Lie.traceInvariantPolynomial_apply_groupLieAlgebraMap`: the polynomials `X ↦ tr(X^k)`
  are additive on block-diagonal matrices, `tr((X ⊕ Y)^k) = tr(X^k) + tr(Y^k)`.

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

/-- The pullback of `f` along the first projection `G × G' → G` evaluates `f` on the first
components. -/
theorem invariantPolynomialComap_fst_apply (f : invariantPolynomials I G W k)
    (v : Fin k → E × E') :
    (invariantPolynomialComap (I' := I.prod I') (MonoidHom.fst G G') f).val v =
      f.val fun i ↦ (v i).1 := by
  rw [invariantPolynomialComap_apply, MonoidHom.groupLieAlgebraMap_fst]
  -- The Lie algebra `GroupLieAlgebra (I.prod I') (G × G')` is `E × E'` by definition.
  rfl

/-- The pullback of `f` along the second projection `G × G' → G'` evaluates `f` on the second
components. -/
theorem invariantPolynomialComap_snd_apply (f : invariantPolynomials I' G' W k)
    (v : Fin k → E × E') :
    (invariantPolynomialComap (I' := I.prod I') (MonoidHom.snd G G') f).val v =
      f.val fun i ↦ (v i).2 := by
  rw [invariantPolynomialComap_apply, MonoidHom.groupLieAlgebraMap_snd]
  -- The Lie algebra `GroupLieAlgebra (I.prod I') (G × G')` is `E × E'` by definition.
  rfl

end Comap

/-- The transport of an invariant polynomial along an equality of degrees `k = l` has the same
polarization, after identifying the indices of the arguments. -/
theorem invariantPolynomials_cast_apply (h : k = l) (f : invariantPolynomials I G W k)
    (v : Fin l → E) :
    (LinearEquiv.cast (R := 𝕜) (M := fun q : ℕ ↦ invariantPolynomials I G W q) h f).val v =
      f.val (v ∘ Fin.cast h) := by
  subst h
  rfl

/-! ### Linear maps of the values -/

section MapCoeff

variable {W' : Type*} [NormedAddCommGroup W'] [NormedSpace 𝕜 W']

/-- **Composition of invariant polynomials with a continuous linear map** `L` of their values:
`(L ∘ f)(X₁, …, X_k) = L (f(X₁, …, X_k))`. For `L` the inclusion `ℝ → ℂ` this views a real-valued
invariant polynomial as a complex-valued one. -/
def invariantPolynomialMapCoeff (L : W →L[𝕜] W') :
    invariantPolynomials I G W k →ₗ[𝕜] invariantPolynomials I G W' k where
  toFun f := ⟨L.compContinuousMultilinearMap f.val,
    mem_symmetric.2 fun v σ ↦ congrArg L (mem_symmetric.1 f.property.1 v σ),
    fun g v ↦ congrArg L (f.property.2 g v)⟩
  map_add' f f' := Subtype.ext <| ContinuousMultilinearMap.ext fun v ↦
    map_add L (f.val v) (f'.val v)
  map_smul' c f := Subtype.ext <| ContinuousMultilinearMap.ext fun v ↦ map_smul L c (f.val v)

@[simp]
theorem coe_invariantPolynomialMapCoeff (L : W →L[𝕜] W') (f : invariantPolynomials I G W k) :
    (invariantPolynomialMapCoeff L f).val = L.compContinuousMultilinearMap f.val := (rfl)

/-- The composite of an invariant polynomial `f` with `L` evaluates `L` on the values of `f`. -/
theorem invariantPolynomialMapCoeff_apply (L : W →L[𝕜] W') (f : invariantPolynomials I G W k)
    (v : Fin k → E) : (invariantPolynomialMapCoeff L f).val v = L (f.val v) := (rfl)

/-- Composition with the identity of the values is the identity. -/
@[simp]
theorem invariantPolynomialMapCoeff_id :
    invariantPolynomialMapCoeff (I := I) (G := G) (k := k) (ContinuousLinearMap.id 𝕜 W) =
      LinearMap.id :=
  LinearMap.ext fun f ↦ Subtype.ext <| ContinuousMultilinearMap.ext fun v ↦ by
    rw [invariantPolynomialMapCoeff_apply, ContinuousLinearMap.id_apply, LinearMap.id_apply]

/-- Composition with `L' ∘ L` is composition with `L`, then with `L'`. -/
theorem invariantPolynomialMapCoeff_comp {W'' : Type*} [NormedAddCommGroup W'']
    [NormedSpace 𝕜 W''] (L' : W' →L[𝕜] W'') (L : W →L[𝕜] W') :
    invariantPolynomialMapCoeff (I := I) (G := G) (k := k) (L'.comp L) =
      (invariantPolynomialMapCoeff L').comp (invariantPolynomialMapCoeff L) :=
  LinearMap.ext fun f ↦ Subtype.ext <| ContinuousMultilinearMap.ext fun v ↦ by
    simp only [LinearMap.comp_apply, invariantPolynomialMapCoeff_apply,
      ContinuousLinearMap.comp_apply]

/-- Pullback along a homomorphism commutes with composition with a linear map of the values. -/
theorem invariantPolynomialComap_invariantPolynomialMapCoeff {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' 1 G']
    (φ : G' →* G) (L : W →L[𝕜] W') (f : invariantPolynomials I G W k) :
    invariantPolynomialComap (I' := I') φ (invariantPolynomialMapCoeff L f) =
      invariantPolynomialMapCoeff L (invariantPolynomialComap φ f) :=
  Subtype.ext <| ContinuousMultilinearMap.ext fun v ↦
    (invariantPolynomialComap_apply φ (invariantPolynomialMapCoeff L f) v).trans <|
      (invariantPolynomialMapCoeff_apply L f _).trans <|
        (congrArg L (invariantPolynomialComap_apply φ f v)).symm.trans
          (invariantPolynomialMapCoeff_apply L (invariantPolynomialComap φ f) v).symm

end MapCoeff

/-! ### Products -/

section Mul

variable [CharZero 𝕜] {W₁ W₂ W₃ : Type*} [NormedAddCommGroup W₁] [NormedSpace 𝕜 W₁]
  [NormedAddCommGroup W₂] [NormedSpace 𝕜 W₂] [NormedAddCommGroup W₃] [NormedSpace 𝕜 W₃]

/-- The **product of invariant polynomials along a pairing** `μ : W₁ × W₂ → W₃` of their values, of
degree `k + l`, as a bilinear map. The polarization of the product of `f` and `g` is the
symmetrization of `(X, Y) ↦ μ(f(X), g(Y))`, and its value at `X` is `μ(f(X, …, X), g(X, …, X))`
(`TauCeti.Lie.invariantPolynomialPair_apply_const`). For scalar values and the multiplication it is
`TauCeti.Lie.invariantPolynomialMul`. -/
def invariantPolynomialPair (μ : W₁ →L[𝕜] W₂ →L[𝕜] W₃) :
    invariantPolynomials I G W₁ k →ₗ[𝕜] invariantPolynomials I G W₂ l →ₗ[𝕜]
      invariantPolynomials I G W₃ (k + l) :=
  LinearMap.mk₂ 𝕜
    (fun f g ↦ invariantPolynomialOfDiagonal (f.val.pairFinAdd μ g.val) fun a X ↦
      (pairFinAdd_apply μ f.val g.val _).trans <| (congrArg₂ (fun x y ↦ μ x y)
        (f.property.2 a fun _ ↦ X) (g.property.2 a fun _ ↦ X)).trans
          (pairFinAdd_apply μ f.val g.val fun _ ↦ X).symm)
    (fun f f' g ↦ Subtype.ext <| by
      simp only [coe_invariantPolynomialOfDiagonal, Submodule.coe_add, pairFinAdd_add_left,
        map_add])
    (fun c f g ↦ Subtype.ext <| by
      simp only [coe_invariantPolynomialOfDiagonal, Submodule.coe_smul, pairFinAdd_smul_left,
        map_smul])
    (fun f g g' ↦ Subtype.ext <| by
      simp only [coe_invariantPolynomialOfDiagonal, Submodule.coe_add, pairFinAdd_add_right,
        map_add])
    (fun c f g ↦ Subtype.ext <| by
      simp only [coe_invariantPolynomialOfDiagonal, Submodule.coe_smul, pairFinAdd_smul_right,
        map_smul])

/-- The polarization of the product of `f` and `g` along `μ` is the symmetrization of
`(X, Y) ↦ μ(f(X), g(Y))`. -/
theorem coe_invariantPolynomialPair (μ : W₁ →L[𝕜] W₂ →L[𝕜] W₃)
    (f : invariantPolynomials I G W₁ k) (g : invariantPolynomials I G W₂ l) :
    (invariantPolynomialPair μ f g).val =
      symmetrize 𝕜 (Fin (k + l)) E W₃ (f.val.pairFinAdd μ g.val) := (rfl)

/-- The value of the product of `f` and `g` along `μ` is `μ` of the values. -/
@[simp]
theorem invariantPolynomialPair_apply_const (μ : W₁ →L[𝕜] W₂ →L[𝕜] W₃)
    (f : invariantPolynomials I G W₁ k) (g : invariantPolynomials I G W₂ l) (X : E) :
    (invariantPolynomialPair μ f g).val (fun _ ↦ X) = μ (f.val fun _ ↦ X) (g.val fun _ ↦ X) := by
  rw [coe_invariantPolynomialPair, symmetrize_apply_const, pairFinAdd_apply]

/-- If the linear maps `L₁`, `L₂`, `L` of the values intertwine the pairings `μ` and `μ'`,
`L(μ(x, y)) = μ'(L₁ x, L₂ y)`, then composition with them is compatible with the products along `μ`
and `μ'`. For the inclusion `ℝ → ℂ` and the multiplications of `ℝ` and `ℂ` this says that the
product of real-valued invariant polynomials may be formed over `ℂ`. For identities `L₁` and `L₂` it
says that composing the product along `μ` with `L` gives the product along `L ∘ μ`. -/
theorem invariantPolynomialMapCoeff_invariantPolynomialPair {W₁' W₂' W₃' : Type*}
    [NormedAddCommGroup W₁'] [NormedSpace 𝕜 W₁'] [NormedAddCommGroup W₂'] [NormedSpace 𝕜 W₂']
    [NormedAddCommGroup W₃'] [NormedSpace 𝕜 W₃'] {μ : W₁ →L[𝕜] W₂ →L[𝕜] W₃}
    {μ' : W₁' →L[𝕜] W₂' →L[𝕜] W₃'} {L₁ : W₁ →L[𝕜] W₁'} {L₂ : W₂ →L[𝕜] W₂'} {L : W₃ →L[𝕜] W₃'}
    (hL : ∀ x y, L (μ x y) = μ' (L₁ x) (L₂ y)) (f : invariantPolynomials I G W₁ k)
    (g : invariantPolynomials I G W₂ l) :
    invariantPolynomialMapCoeff L (invariantPolynomialPair μ f g) =
      invariantPolynomialPair μ' (invariantPolynomialMapCoeff L₁ f)
        (invariantPolynomialMapCoeff L₂ g) :=
  invariantPolynomials_ext fun X ↦ by
    simp only [invariantPolynomialMapCoeff_apply, invariantPolynomialPair_apply_const, hL]

/-- The **product of invariant polynomials**, of degree `k + l`, as a bilinear map: the product
`TauCeti.Lie.invariantPolynomialPair` along the multiplication of `𝕜`. The polarization of the
product of `f` and `g` is the symmetrization of `(X, Y) ↦ f(X) g(Y)`, and its value at `X` is
`f(X, …, X) g(X, …, X)` (`TauCeti.Lie.invariantPolynomialMul_apply_const`). -/
def invariantPolynomialMul :
    invariantPolynomials I G 𝕜 k →ₗ[𝕜] invariantPolynomials I G 𝕜 l →ₗ[𝕜]
      invariantPolynomials I G 𝕜 (k + l) :=
  invariantPolynomialPair (ContinuousLinearMap.mul 𝕜 𝕜)

/-- The product of scalar-valued invariant polynomials is their product along the
multiplication. -/
theorem invariantPolynomialMul_def (f : invariantPolynomials I G 𝕜 k)
    (g : invariantPolynomials I G 𝕜 l) :
    invariantPolynomialMul f g = invariantPolynomialPair (ContinuousLinearMap.mul 𝕜 𝕜) f g :=
  (rfl)

/-- The polarization of a product of invariant polynomials is the average of
`f(v_{σ 1}, …, v_{σ k}) g(v_{σ (k + 1)}, …, v_{σ (k + l)})` over the permutations `σ`. -/
theorem invariantPolynomialMul_apply (f : invariantPolynomials I G 𝕜 k)
    (g : invariantPolynomials I G 𝕜 l) (v : Fin (k + l) → E) :
    (invariantPolynomialMul f g).val v = ((k + l).factorial : 𝕜)⁻¹ *
      ∑ σ : Equiv.Perm (Fin (k + l)),
        f.val (fun i ↦ v (σ (Fin.castAdd l i))) * g.val fun j ↦ v (σ (Fin.natAdd k j)) := by
  rw [invariantPolynomialMul_def, coe_invariantPolynomialPair, symmetrize_apply,
    Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
  simp only [Function.comp_apply, pairFinAdd_apply, ContinuousLinearMap.mul_apply']

/-- The value of a product of invariant polynomials is the product of the values. -/
@[simp]
theorem invariantPolynomialMul_apply_const (f : invariantPolynomials I G 𝕜 k)
    (g : invariantPolynomials I G 𝕜 l) (X : E) :
    (invariantPolynomialMul f g).val (fun _ ↦ X) = f.val (fun _ ↦ X) * g.val fun _ ↦ X := by
  rw [invariantPolynomialMul_def, invariantPolynomialPair_apply_const,
    ContinuousLinearMap.mul_apply']

/-- Pullback along a homomorphism is compatible with products of invariant polynomials along a
pairing. -/
theorem invariantPolynomialComap_invariantPolynomialPair {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' 1 G']
    (φ : G' →* G) (μ : W₁ →L[𝕜] W₂ →L[𝕜] W₃) (f : invariantPolynomials I G W₁ k)
    (g : invariantPolynomials I G W₂ l) :
    invariantPolynomialComap (I' := I') φ (invariantPolynomialPair μ f g) =
      invariantPolynomialPair μ (invariantPolynomialComap φ f) (invariantPolynomialComap φ g) :=
  invariantPolynomials_ext fun X ↦ by
    simp only [invariantPolynomialPair_apply_const, invariantPolynomialComap_apply]
    -- The values `dφ X` lie in the Lie algebra `GroupLieAlgebra I G`, a synonym of `E`.
    exact invariantPolynomialPair_apply_const μ f g _

/-- Pullback along a homomorphism is compatible with products of invariant polynomials. -/
theorem invariantPolynomialComap_invariantPolynomialMul {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' 1 G']
    (φ : G' →* G) (f : invariantPolynomials I G 𝕜 k) (g : invariantPolynomials I G 𝕜 l) :
    invariantPolynomialComap (I' := I') φ (invariantPolynomialMul f g) =
      invariantPolynomialMul (invariantPolynomialComap φ f) (invariantPolynomialComap φ g) := by
  rw [invariantPolynomialMul_def, invariantPolynomialMul_def,
    invariantPolynomialComap_invariantPolynomialPair]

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

/-- **Pullback of the trace polynomials**: along a homomorphism `φ : G' → G` the trace polynomials
of `ρ` pull back to those of `ρ ∘ φ`. -/
theorem invariantPolynomialComap_traceInvariantPolynomial {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' 1 G']
    {φ : G' →* G} (hφ : MDifferentiableAt I' I φ 1) {ρ : G →* A}
    (hρ : MDifferentiableAt I 𝓘(𝕜, A) ρ 1) (τ : A →L[𝕜] W) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (k : ℕ) :
    invariantPolynomialComap (I' := I') φ (traceInvariantPolynomial (I := I) ρ τ hτ k) =
      traceInvariantPolynomial (I := I') (ρ.comp φ) τ hτ k := by
  refine invariantPolynomials_ext fun X ↦ ?_
  have h : mvfderiv I' (ρ.comp φ) 1 X = mvfderiv I ρ 1 (φ.groupLieAlgebraMap I' I X) :=
    MonoidHom.mvfderiv_comp_one_apply hρ hφ X
  rw [traceInvariantPolynomial_apply_const, h, invariantPolynomialComap_apply]
  exact traceInvariantPolynomial_apply_const ρ τ hτ _

end Trace

/-! ### Traces of powers of block-diagonal matrices -/

section BlockDiagonal

variable [CharZero 𝕜] {A A₁ A₂ : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] [NormedRing A₁]
  [NormedAlgebra 𝕜 A₁] [NormedRing A₂] [NormedAlgebra 𝕜 A₂]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners 𝕜 E₁ H₁} {G₁ : Type*} [TopologicalSpace G₁] [ChartedSpace H₁ G₁]
  [Group G₁] [LieGroup I₁ 1 G₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners 𝕜 E₂ H₂} {G₂ : Type*} [TopologicalSpace G₂] [ChartedSpace H₂ G₂]
  [Group G₂] [LieGroup I₂ 1 G₂]

/-- **Traces of powers are additive on block-diagonal matrices.** Let `φ : G₁ × G₂ → G` be a
homomorphism and let `ρ`, `ρ₁`, `ρ₂` be representations of `G`, `G₁`, `G₂` in normed algebras such
that `ρ(φ(g, h)) = j(ρ₁ g, ρ₂ h)` for a continuous algebra homomorphism `j : A₁ × A₂ → A` with
`τ(j(a, b)) = τ₁ a + τ₂ b`. The main example is the inclusion `j` of the block-diagonal matrices,
with the matrix traces. Then the polynomial `X ↦ τ((dρ X)^k)` takes the value
`τ₁((dρ₁ X₁)^k) + τ₂((dρ₂ X₂)^k)` at `dφ(X₁, X₂)`. -/
theorem traceInvariantPolynomial_apply_groupLieAlgebraMap {φ : G₁ × G₂ →* G}
    (hφ : MDifferentiableAt (I₁.prod I₂) I φ 1) {ρ : G →* A} (hρ : MDifferentiableAt I 𝓘(𝕜, A) ρ 1)
    {ρ₁ : G₁ →* A₁} (hρ₁ : MDifferentiableAt I₁ 𝓘(𝕜, A₁) ρ₁ 1) {ρ₂ : G₂ →* A₂}
    (hρ₂ : MDifferentiableAt I₂ 𝓘(𝕜, A₂) ρ₂ 1) (j : A₁ × A₂ →A[𝕜] A)
    (hj : ∀ g, ρ (φ g) = j (ρ₁ g.1, ρ₂ g.2)) {τ : A →L[𝕜] W} (hτ : ∀ a b, τ (a * b) = τ (b * a))
    {τ₁ : A₁ →L[𝕜] W} (hτ₁ : ∀ a b, τ₁ (a * b) = τ₁ (b * a)) {τ₂ : A₂ →L[𝕜] W}
    (hτ₂ : ∀ a b, τ₂ (a * b) = τ₂ (b * a)) (hτj : ∀ a, τ (j a) = τ₁ a.1 + τ₂ a.2) (k : ℕ)
    (X : E₁ × E₂) :
    (traceInvariantPolynomial (I := I) ρ τ hτ k).val
        (fun _ ↦ φ.groupLieAlgebraMap (I₁.prod I₂) I X) =
      (traceInvariantPolynomial (I := I₁) ρ₁ τ₁ hτ₁ k).val (fun _ ↦ X.1) +
        (traceInvariantPolynomial (I := I₂) ρ₂ τ₂ hτ₂ k).val fun _ ↦ X.2 := by
  refine (traceInvariantPolynomial_apply_const ρ τ hτ _).trans ?_
  rw [φ.mvfderiv_groupLieAlgebraMap_prod hφ hρ hρ₁ hρ₂ j.toContinuousLinearMap hj X]
  refine (congrArg τ (map_pow j _ k).symm).trans ?_
  rw [hτj, Prod.pow_mk, traceInvariantPolynomial_apply_const, traceInvariantPolynomial_apply_const]

end BlockDiagonal

end TauCeti.Lie
