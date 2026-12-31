/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.Multilinear.Topology
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Pairing
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Continuous bilinear maps

A family of continuous bilinear maps gives a continuous bilinear map into the product
(`ContinuousLinearMap.piBilin`), with coordinatewise evaluation.

Evaluating continuous linear maps at a fixed vector `v` (`ContinuousLinearMap.apply 𝕜 G v`) has
operator norm at most `‖v‖` (`ContinuousLinearMap.opNorm_apply_apply_le`). Every continuous
`R`-linear endomorphism of a commutative semiring `R` is its value at `1` times the identity
(`ContinuousLinearMap.eq_apply_one_smul_id`), and every continuous `𝕜`-bilinear map
`𝕜 →L[𝕜] 𝕜 →L[𝕜] 𝕜` on a nontrivially normed field `𝕜` is its value at `(1, 1)` times
`ContinuousLinearMap.mul 𝕜 𝕜` (`ContinuousLinearMap.eq_apply_one_one_smul_mul`).

A continuous linear map `u : W →L[𝕜] V` pulls a continuous bilinear map `B` on `V` back to the
bilinear map `B (u ·) (u ·)` on `W`. This operation is itself continuous and linear in `B`
(`ContinuousLinearMap.pullbackBilinL`), so that it commutes with derivatives of families of
bilinear maps, such as the coordinate expressions of metrics. In particular, pulling back each
value of a continuous family of multilinear maps valued in bilinear maps, along `u` in every
argument, gives a continuous family
(`Continuous.pullbackBilinL_compContinuousMultilinearMap`). Pulling back along a bijection preserves
nondegeneracy (`ContinuousLinearMap.injective_bilinearComp`). Pulling back a continuous family
of bilinear maps along two fixed maps is also a continuous linear operation
(`ContinuousLinearMap.bilinearCompL`), giving `ContinuousOn.bilinearComp` and
`Continuous.bilinearComp` even when all spaces are only seminormed.

If a target form bounded below on the diagonal by `a ‖w‖²` with `a > 0` pulls back to a
source form bounded above on the diagonal by `C ‖v‖²`, the map has operator norm at most
`√(C / a)` (`ContinuousLinearMap.opNorm_le_sqrt_of_pullback_quadratic_bounds`).

The quadratic map `x ↦ B x x` of a continuous bilinear map is Lipschitz on every ball, with a
constant proportional to the radius: `‖B x x - B y y‖ ≤ ‖B‖ (‖x‖ + ‖y‖) ‖x - y‖`
(`ContinuousLinearMap.norm_apply_apply_sub_apply_apply_le`). This is the quadratic estimate on the
nonlinear terms of an equation that is quadratic in its unknown.

For a continuous map of two variables, semilinear in each argument with respect to isometric
scalar homomorphisms (for instance sesquilinear), the sum `∑ i ∈ s, A (u i) (v i)` is bounded by
`‖A‖ * ∑ i ∈ s, ‖u i‖ * ‖v i‖` (`ContinuousLinearMap.norm_sum_apply_apply_le`); along a finite
orthonormal basis taken twice, this is the dimension times `‖A‖`. Every value satisfies the
Young-type bound `‖B u v‖ ≤ ‖B‖ * ((c⁻¹ * ‖u‖ ^ 2 + c * ‖v‖ ^ 2) / 2)` for `c > 0`
(`ContinuousLinearMap.norm_apply_apply_le_mul_add_sq`), and an `RCLike`-valued sesquilinear (or
bilinear) form `a` satisfies `|RCLike.re (a u u)| ≤ ‖a‖ * ‖u‖ ^ 2`
(`ContinuousLinearMap.abs_re_apply_self_le`), whence
`√(RCLike.re (a u u)) ≤ √‖a‖ * ‖u‖` (`ContinuousLinearMap.sqrt_re_apply_self_le_mul_norm`). For a
real form nonpositive on the kernel of a
functional, `ContinuousLinearMap.apply_self_le_of_nonpos_on_ker` bounds its diagonal by a
multiple of the absolute value of the functional.

For a continuous bilinear map `B : G × V → H`, the expression `B(A ∘ D, v)` is linear in each of
`A`, `D` and `v`; `ContinuousLinearMap.compPrecompL E F B` is the continuous bilinear map
`(D, v) ↦ (A ↦ B(A ∘ D, v))` that treats `A` as a separate factor
(`ContinuousLinearMap.compPrecompL_apply`). The derivative of a convolution with a scalar kernel is
computed along `precompR` of the scalar multiplication, which is the scalar multiplication of the
space of continuous linear maps (`ContinuousLinearMap.precompR_lsmul`).

Postcomposition with a continuous linear map `a` has norm at most `‖a‖`
(`ContinuousLinearMap.norm_compL_apply_le`). Composing a bilinear map `f` with linear maps `g` and
`h` gives a bilinear map of norm at most `‖f‖ ‖g‖ ‖h‖` (`ContinuousLinearMap.norm_bilinearComp_le`),
and the bilinear map
`(h, k) ↦ B h k • c` has norm at most `‖c‖ ‖B‖`
(`ContinuousLinearMap.norm_smulRightL_flip_comp_le`).

Pulling back along continuous linear equivalences keeps a bilinear map `B₀ : V →L V' →L G`
invertible as a map to the dual (`ContinuousLinearMap.IsInvertible.bilinearComp`), and
conversely (`ContinuousLinearMap.isInvertible_bilinearComp_iff`). It conjugates the comparison
operator `B₀⁻¹ ∘ B` of two such maps by the equivalence in the first slot
(`ContinuousLinearMap.inverse_bilinearComp_comp_bilinearComp`). This is how operators built from a
pair of bilinear forms, such as the Morse congruence of a form with a reference form, transform
under a linear change of coordinates.

An invertible bilinear map `B₀ : V →L V →L G` determines adjoints of operators on `V`: the
adjoint `ContinuousLinearMap.pairingAdjoint B₀ X` is characterized by
`B₀ (adj X w) w' = B₀ w (X w')` (`ContinuousLinearMap.IsInvertible.pairingAdjoint_apply`). It
reverses products, fixes the identity, and tends to the identity as `B₀` stays near an
invertible map and `X` tends to the identity. On Banach spaces the comparison operator
`B₀⁻¹ ∘ B` also tends to the identity as both maps tend to the same invertible map
(`ContinuousLinearMap.IsInvertible.tendsto_inverse_comp`).

On normable spaces over nontrivially normed fields, with isometric scalar homomorphisms `σ₁₃`,
`σ₂₃` and `σ₂₃` surjective, the flip of a continuous pairing `μ : E →SL[σ₁₃] F →SL[σ₂₃] H` is
Mathlib's flip: `μ.toLinearMap.pairingFlip hμ = μ.flip`, where `hμ` is a proof of joint continuity
of `μ`, that is, continuity of `Function.uncurry fun x y ↦ μ x y`, which callers supply
explicitly (`ContinuousLinearMap.pairingFlip_eq_flip`). Forgetting continuity via
`ContinuousLinearMap.toLinearMap₁₂` commutes with `flip` and `bilinearComp`
(`ContinuousLinearMap.toLinearMap₁₂_flip`, `ContinuousLinearMap.toLinearMap₁₂_bilinearComp`).
For a form `B : V →L[𝕜] V →L[𝕜] 𝕜`, the latter reads `ContinuousLinearMap.toBilinForm_bilinearComp`:
the continuous pull-back of `B`, read as a bilinear form, is the pull-back of the bilinear form.
Forgetting continuity also commutes with negation and scalar multiplication of forms
(`ContinuousLinearMap.toBilinForm_neg`, `ContinuousLinearMap.toBilinForm_smul`).

Koszul's formula bounds a symmetric bilinear map `S` through a coercive symmetric pairing `B`: if
`D a b c = B (S a b) (L c) + B (L b) (S a c)` is bounded by `κ ‖a‖ ‖b‖ ‖c‖` and `L` has right
inverses of norm at most `k`, then `‖S‖ ≤ 3 k κ / (2 m)`
(`TauCeti.opNorm_le_of_abs_le_of_coercive`). This is how the second derivative of an isometry
between two metrics is bounded by the derivatives of the metrics, as the Christoffel symbols are
recovered from the derivatives of a metric.
-/

public section

noncomputable section

namespace ContinuousLinearMap

section QuadraticPullback

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- A quadratic pullback identity bounds the operator norm of the intervening map. -/
theorem opNorm_le_sqrt_of_pullback_quadratic_bounds
    (D : E →L[ℝ] F) (A : E →L[ℝ] E →L[ℝ] ℝ) (B : F →L[ℝ] F →L[ℝ] ℝ)
    {a C : ℝ} (ha : 0 < a)
    (hA : ∀ v : E, A v v ≤ C * ‖v‖ ^ 2)
    (hB : ∀ w : F, a * ‖w‖ ^ 2 ≤ B w w)
    (hmetric : ∀ v, B (D v) (D v) = A v v) :
    ‖D‖ ≤ Real.sqrt (C / a) := by
  apply D.opNorm_le_sqrt_of_forall_sq_norm_le
  intro v
  rw [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm (‖D v‖ ^ 2) a]
  exact (hB _).trans ((hmetric v).le.trans (hA v))

end QuadraticPullback

/-- Every continuous `R`-linear endomorphism of a commutative semiring `R` with continuous scalar
multiplication is its value at `1` times `ContinuousLinearMap.id R R`. -/
theorem eq_apply_one_smul_id {R : Type*} [CommSemiring R] [TopologicalSpace R]
    [ContinuousConstSMul R R] (D : R →L[R] R) :
    D = D 1 • ContinuousLinearMap.id R R :=
  ext_ring <| by simp

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {V W G : Type*} [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [SeminormedAddCommGroup W] [NormedSpace 𝕜 W] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Every continuous `𝕜`-bilinear map `𝕜 →L[𝕜] 𝕜 →L[𝕜] 𝕜` on a nontrivially normed field `𝕜` is its
value at `(1, 1)` times `ContinuousLinearMap.mul 𝕜 𝕜`. -/
theorem eq_apply_one_one_smul_mul (H : 𝕜 →L[𝕜] 𝕜 →L[𝕜] 𝕜) :
    H = H 1 1 • ContinuousLinearMap.mul 𝕜 𝕜 :=
  ext_ring <| ext_ring <| by simp

/-- Evaluating continuous linear maps at a fixed vector `v : V` has operator norm at most
`‖v‖`. -/
theorem opNorm_apply_apply_le (v : V) : ‖apply 𝕜 G v‖ ≤ ‖v‖ :=
  opNorm_le_bound _ (norm_nonneg v) fun L ↦ by
    simpa only [apply_apply, mul_comm] using L.le_opNorm v

/-- Postcomposition `b ↦ a ∘ b` with a continuous linear map `a` has operator norm at most
`‖a‖`. -/
theorem norm_compL_apply_le (a : W →L[𝕜] G) : ‖compL 𝕜 V W G a‖ ≤ ‖a‖ :=
  (le_of_opNorm_le _ (norm_compL_le 𝕜 V W G) a).trans (by rw [one_mul])

/-- A family of continuous bilinear maps is a continuous bilinear map into the product. -/
def piBilin {ι : Type*} {G : ι → Type*}
    [∀ i, SeminormedAddCommGroup (G i)] [∀ i, NormedSpace 𝕜 (G i)]
    (B : ∀ i, V →L[𝕜] W →L[𝕜] G i) : V →L[𝕜] W →L[𝕜] ∀ i, G i :=
  (ContinuousLinearMap.piEquivL 𝕜 W G).toContinuousLinearMap.comp (ContinuousLinearMap.pi B)

@[simp]
theorem piBilin_apply {ι : Type*} {G : ι → Type*}
    [∀ i, SeminormedAddCommGroup (G i)] [∀ i, NormedSpace 𝕜 (G i)]
    (B : ∀ i, V →L[𝕜] W →L[𝕜] G i) (x : V) (y : W) (i : ι) :
    piBilin B x y i = B i x y :=
  (rfl)

section BilinearComp

variable {V' W' : Type*} [SeminormedAddCommGroup V'] [NormedSpace 𝕜 V']
  [SeminormedAddCommGroup W'] [NormedSpace 𝕜 W']

/-- Pull back a bilinear map along `e` in the first slot and `f` in the second slot, as a
continuous linear map in the bilinear map. -/
def bilinearCompL (e : V' →L[𝕜] V) (f : W' →L[𝕜] W) :
    (V →L[𝕜] W →L[𝕜] G) →L[𝕜] V' →L[𝕜] W' →L[𝕜] G :=
  (compL 𝕜 V' (W →L[𝕜] G) (W' →L[𝕜] G) ((compL 𝕜 W' W G).flip f)).comp
    ((compL 𝕜 V' V (W →L[𝕜] G)).flip e)

/-- The bundled pullback acts by precomposition in both slots. -/
@[simp]
theorem bilinearCompL_apply (e : V' →L[𝕜] V) (f : W' →L[𝕜] W)
    (B : V →L[𝕜] W →L[𝕜] G) : bilinearCompL e f B = B.bilinearComp e f := by
  ext v w
  simp only [bilinearCompL, comp_apply, compL_apply, flip_apply, bilinearComp_apply]

end BilinearComp

section CompPrecompL

variable {E F H : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup H] [NormedSpace 𝕜 H]

variable (E F) in
/-- For a continuous bilinear map `B : G × V → H`, the continuous bilinear map
`(D, v) ↦ (A ↦ B.precompL E (A ∘L D) v)`. It writes the expression `B(A ∘ D, v)`, which is linear
in each of `A`, `D` and `v`, as `compPrecompL E F B D v` applied to `A`, so that `A` can be
treated as one factor of a product and `(D, v)` as the other. In the chain rule
`D B(g ∘ u, v) = B(Dg(u) ∘ Du, v) + B(g ∘ u, Dv)` this separates `Dg(u)` from `Du` and `v`. -/
def compPrecompL (B : G →L[𝕜] V →L[𝕜] H) :
    (E →L[𝕜] F) →L[𝕜] V →L[𝕜] (F →L[𝕜] G) →L[𝕜] E →L[𝕜] H :=
  (((compL 𝕜 (F →L[𝕜] G) (E →L[𝕜] G) (E →L[𝕜] H)).comp (B.precompL E).flip).flip).comp
    (compL 𝕜 E F G).flip

@[simp]
theorem compPrecompL_apply (B : G →L[𝕜] V →L[𝕜] H) (D : E →L[𝕜] F) (v : V)
    (A : F →L[𝕜] G) : compPrecompL E F B D v A = B.precompL E (A.comp D) v :=
  (rfl)

variable (𝕜 E F) in
/-- `precompR` of the scalar multiplication of `F`, the bilinear map along which derivatives of
convolutions with a scalar kernel are computed, is the scalar multiplication of `E →L[𝕜] F`. -/
@[simp]
theorem precompR_lsmul : (lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] F →L[𝕜] F).precompR E = lsmul 𝕜 𝕜 := by
  ext g v
  simp only [precompR_apply, compL_apply, comp_apply, lsmul_apply, smul_apply]

end CompPrecompL

/-- Pulling a continuous bilinear map back along a continuous linear map `u`,
`B ↦ B (u ·) (u ·)`, as a continuous linear map in `B`. -/
def pullbackBilinL (u : W →L[𝕜] V) : (V →L[𝕜] V →L[𝕜] G) →L[𝕜] W →L[𝕜] W →L[𝕜] G :=
  bilinearCompL u u

@[simp]
theorem pullbackBilinL_apply (u : W →L[𝕜] V) (B : V →L[𝕜] V →L[𝕜] G) (v w : W) :
    pullbackBilinL u B v w = B (u v) (u w) :=
  (rfl)

/-- `pullbackBilinL u` precomposes a bilinear map with `u`, and then each of its values with `u`.
In this form it is visibly built from `u` by continuous linear operations, so that, for instance,
its regularity in `u` follows from that of the precomposition maps `compL`. -/
theorem pullbackBilinL_eq_comp (u : W →L[𝕜] V) :
    pullbackBilinL (G := G) u =
      (compL 𝕜 W (V →L[𝕜] G) (W →L[𝕜] G) ((compL 𝕜 W V G).flip u)).comp
        ((compL 𝕜 W V (V →L[𝕜] G)).flip u) :=
  (rfl)

/-- The quadratic map `x ↦ B x x` of a continuous bilinear map `B` satisfies
`‖B x x - B y y‖ ≤ ‖B‖ (‖x‖ + ‖y‖) ‖x - y‖`. -/
theorem norm_apply_apply_sub_apply_apply_le (B : V →L[𝕜] V →L[𝕜] G) (x y : V) :
    ‖B x x - B y y‖ ≤ ‖B‖ * (‖x‖ + ‖y‖) * ‖x - y‖ := by
  have h : B x x - B y y = B x (x - y) + B (x - y) y := by
    simp only [map_sub, sub_apply]
    abel
  rw [h]
  calc ‖B x (x - y) + B (x - y) y‖ ≤ ‖B‖ * ‖x‖ * ‖x - y‖ + ‖B‖ * ‖x - y‖ * ‖y‖ :=
        (norm_add_le _ _).trans (add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _))
    _ = ‖B‖ * (‖x‖ + ‖y‖) * ‖x - y‖ := by ring

/-- Pulling a nondegenerate bilinear map back along a bijective continuous linear map keeps it
nondegenerate. -/
theorem injective_bilinearComp {B : V →L[𝕜] V →L[𝕜] G} (hB : Function.Injective B)
    {u : W →L[𝕜] V} (hu : Function.Bijective u) : Function.Injective (B.bilinearComp u u) := by
  intro w w' hww'
  refine hu.1 (hB ?_)
  ext v
  obtain ⟨v, rfl⟩ := hu.2 v
  exact congrArg (fun φ ↦ φ v) hww'

section Invertible

variable {V' W' : Type*} [SeminormedAddCommGroup V'] [NormedSpace 𝕜 V']
  [SeminormedAddCommGroup W'] [NormedSpace 𝕜 W']

/-- Pulling a bilinear map that is invertible, as a map to the space of linear maps on its
second argument, back along continuous linear equivalences in both arguments keeps it
invertible. -/
theorem IsInvertible.bilinearComp {B₀ : V →L[𝕜] V' →L[𝕜] G} (hB₀ : B₀.IsInvertible)
    (e₁ : W ≃L[𝕜] V) (e₂ : W' ≃L[𝕜] V') :
    (B₀.bilinearComp (e₁ : W →L[𝕜] V) (e₂ : W' →L[𝕜] V')).IsInvertible := by
  refine .of_inverse (g := (e₁.symm : V →L[𝕜] W) ∘L B₀.inverse ∘L
    (compL 𝕜 V' W' G).flip (e₂.symm : V' →L[𝕜] W')) ?_ ?_
  · ext φ x
    simp [hB₀.self_apply_inverse]
  · ext x
    have h : (B₀.bilinearComp (e₁ : W →L[𝕜] V) (e₂ : W' →L[𝕜] V') x).comp
        (e₂.symm : V' →L[𝕜] W') = B₀ (e₁ x) := by
      ext y
      simp
    simp [h, hB₀.inverse_apply_self]

/-- A bilinear map is invertible, as a map to the space of linear maps on its second argument,
exactly when its pullback along continuous linear equivalences in both arguments is. -/
@[simp]
theorem isInvertible_bilinearComp_iff {B₀ : V →L[𝕜] V' →L[𝕜] G} (e₁ : W ≃L[𝕜] V)
    (e₂ : W' ≃L[𝕜] V') :
    (B₀.bilinearComp (e₁ : W →L[𝕜] V) (e₂ : W' →L[𝕜] V')).IsInvertible ↔ B₀.IsInvertible := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.bilinearComp e₁ e₂⟩
  have hB₀ : B₀ = (B₀.bilinearComp (e₁ : W →L[𝕜] V) (e₂ : W' →L[𝕜] V')).bilinearComp
      (e₁.symm : V →L[𝕜] W) (e₂.symm : V' →L[𝕜] W') := by
    ext x y
    simp
  rw [hB₀]
  exact h.bilinearComp e₁.symm e₂.symm

/-- Pulling two bilinear maps back along continuous linear equivalences conjugates their
comparison operator `B₀⁻¹ ∘ B` by the equivalence `e₁` in the first argument. If `B₀` is not
invertible, both sides vanish. -/
theorem inverse_bilinearComp_comp_bilinearComp (B₀ B : V →L[𝕜] V' →L[𝕜] G) (e₁ : W ≃L[𝕜] V)
    (e₂ : W' ≃L[𝕜] V') :
    (B₀.bilinearComp (e₁ : W →L[𝕜] V) (e₂ : W' →L[𝕜] V')).inverse ∘L
        B.bilinearComp (e₁ : W →L[𝕜] V) (e₂ : W' →L[𝕜] V') =
      (e₁.symm : V →L[𝕜] W) ∘L (B₀.inverse ∘L B) ∘L (e₁ : W →L[𝕜] V) := by
  by_cases hB₀ : B₀.IsInvertible
  swap
  · rw [inverse_of_not_isInvertible (by rwa [isInvertible_bilinearComp_iff]),
      inverse_of_not_isInvertible hB₀]
    simp
  ext w
  rw [comp_apply, (hB₀.bilinearComp e₁ e₂).inverse_apply_eq]
  ext w'
  simp [hB₀.self_apply_inverse]

end Invertible

section PairingAdjoint

open Filter Topology

/-- The adjoint of an operator `X` on `V` for the pairing `B₀`, `B₀⁻¹ ∘ (· ∘ X) ∘ B₀`. When
`B₀` is invertible it is characterized by `B₀ (adj X w) w' = B₀ w (X w')`
(`ContinuousLinearMap.IsInvertible.pairingAdjoint_apply`). -/
def pairingAdjoint (B₀ : V →L[𝕜] V →L[𝕜] G) (X : V →L[𝕜] V) : V →L[𝕜] V :=
  B₀.inverse ∘L ((compL 𝕜 V V G).flip X ∘L B₀)

/-- The adjoint for the pairing `B₀` is `B₀⁻¹ ∘ (· ∘ X) ∘ B₀`. -/
theorem pairingAdjoint_def (B₀ : V →L[𝕜] V →L[𝕜] G) (X : V →L[𝕜] V) :
    pairingAdjoint B₀ X = B₀.inverse ∘L ((compL 𝕜 V V G).flip X ∘L B₀) := by
  rw [pairingAdjoint]

variable {B₀ : V →L[𝕜] V →L[𝕜] G}

/-- The defining property of the adjoint for an invertible pairing. -/
@[simp] theorem IsInvertible.pairingAdjoint_apply (hB₀ : B₀.IsInvertible) (X : V →L[𝕜] V)
    (w w' : V) :
    B₀ (pairingAdjoint B₀ X w) w' = B₀ w (X w') := by
  simp [pairingAdjoint, hB₀.self_apply_inverse]

/-- Operators are determined by their pairings against an invertible bilinear map. -/
theorem IsInvertible.ext_of_pairing (hB₀ : B₀.IsInvertible) {X Y : V →L[𝕜] V}
    (h : ∀ w w', B₀ (X w) w' = B₀ (Y w) w') : X = Y :=
  ext fun w ↦ hB₀.bijective.injective (ext (h w))

/-- The adjoint for an invertible pairing reverses products. -/
theorem IsInvertible.pairingAdjoint_mul (hB₀ : B₀.IsInvertible) (X Y : V →L[𝕜] V) :
    pairingAdjoint B₀ (X * Y) = pairingAdjoint B₀ Y * pairingAdjoint B₀ X :=
  hB₀.ext_of_pairing fun w w' ↦ by
    simp only [hB₀.pairingAdjoint_apply, mul_apply_eq_comp]

/-- The adjoint of the identity for an invertible pairing is the identity. -/
@[simp] theorem IsInvertible.pairingAdjoint_one (hB₀ : B₀.IsInvertible) :
    pairingAdjoint B₀ (1 : V →L[𝕜] V) = 1 :=
  hB₀.ext_of_pairing fun w w' ↦ by simp [hB₀.pairingAdjoint_apply]

end PairingAdjoint

section Tendsto

open Filter Topology

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- The comparison operator `e₀⁻¹ ∘ e` tends to the identity as both maps tend to the same
invertible map. -/
theorem IsInvertible.tendsto_inverse_comp {e : E →L[𝕜] F} (he : e.IsInvertible) :
    Tendsto (fun p : (E →L[𝕜] F) × (E →L[𝕜] F) ↦ p.1.inverse ∘L p.2) (𝓝 (e, e)) (𝓝 1) := by
  have h₁ : ContinuousAt (fun p : (E →L[𝕜] F) × (E →L[𝕜] F) ↦ p.1.inverse) (e, e) :=
    ContinuousAt.comp (f := Prod.fst) (x := (e, e))
      (he.contDiffAt_map_inverse (n := 0)).continuousAt continuousAt_fst
  have h := h₁.clm_comp continuousAt_snd
  simpa only [he.inverse_comp_self, ← one_def] using h.tendsto

/-- The adjoint of `X` for the pairing `B₀` tends to the identity as `B₀` tends to an
invertible pairing and `X` tends to the identity. -/
theorem IsInvertible.tendsto_pairingAdjoint {B₀ : E →L[𝕜] E →L[𝕜] H} (hB₀ : B₀.IsInvertible) :
    Tendsto (fun q : (E →L[𝕜] E →L[𝕜] H) × (E →L[𝕜] E) ↦ pairingAdjoint q.1 q.2)
      (𝓝 (B₀, 1)) (𝓝 1) := by
  have h₁ : ContinuousAt (fun q : (E →L[𝕜] E →L[𝕜] H) × (E →L[𝕜] E) ↦ q.1.inverse) (B₀, 1) :=
    ContinuousAt.comp (f := Prod.fst) (x := (B₀, 1))
      (hB₀.contDiffAt_map_inverse (n := 0)).continuousAt continuousAt_fst
  have h₂ : ContinuousAt (fun q : (E →L[𝕜] E →L[𝕜] H) × (E →L[𝕜] E) ↦
      (compL 𝕜 E E H).flip q.2) (B₀, 1) :=
    ((compL 𝕜 E E H).flip).continuous.continuousAt.comp continuousAt_snd
  have h : ContinuousAt (fun q : (E →L[𝕜] E →L[𝕜] H) × (E →L[𝕜] E) ↦
      pairingAdjoint q.1 q.2) (B₀, 1) :=
    h₁.clm_comp (h₂.clm_comp continuousAt_fst)
  simpa only [hB₀.pairingAdjoint_one] using h.tendsto

end Tendsto

section PairingFlip

variable {𝕜₂ 𝕜₃ E F H : Type*} [NontriviallyNormedField 𝕜₂] [NontriviallyNormedField 𝕜₃]
  {σ₁₃ : 𝕜 →+* 𝕜₃} {σ₂₃ : 𝕜₂ →+* 𝕜₃} [RingHomIsometric σ₁₃] [RingHomIsometric σ₂₃]
  [RingHomSurjective σ₂₃]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsNormableSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜₂ F] [TopologicalSpace F] [IsNormableSpace 𝕜₂ F]
  [AddCommGroup H] [Module 𝕜₃ H] [TopologicalSpace H] [IsNormableSpace 𝕜₃ H]

/-- On normable spaces, when both scalar homomorphisms are isometric and the second is
surjective, the flip of a continuous pairing `μ` is Mathlib's flip:
`μ.toLinearMap.pairingFlip hμ = μ.flip`, where the caller supplies `hμ`, a proof of joint
continuity of `μ` (continuity of the uncurried pairing `Function.uncurry fun x y ↦ μ x y`). The
topological additive group structures of `F` and `H` used by `LinearMap.pairingFlip`, by
Mathlib's flip and by the topology of `F →SL[σ₂₃] H` come from their normability
(`PolynormableSpace.isTopologicalAddGroup`). -/
@[simp]
theorem pairingFlip_eq_flip
    (μ : haveI := PolynormableSpace.isTopologicalAddGroup 𝕜₃ H; E →SL[σ₁₃] F →SL[σ₂₃] H)
    (hμ : Continuous (Function.uncurry fun x y ↦ μ x y)) :
    haveI := PolynormableSpace.isTopologicalAddGroup 𝕜₂ F
    haveI := PolynormableSpace.isTopologicalAddGroup 𝕜₃ H
    μ.toLinearMap.pairingFlip hμ = μ.flip := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜₂ F
  have := PolynormableSpace.isTopologicalAddGroup 𝕜₃ H
  ext
  rw [LinearMap.pairingFlip_apply, coe_coe, flip_apply]

end PairingFlip

end ContinuousLinearMap

namespace ContinuousLinearMap

section Semilinear₂

variable {𝕜 𝕜₂ 𝕜₃ E F G : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  [NontriviallyNormedField 𝕜₃] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F] [SeminormedAddCommGroup G] [NormedSpace 𝕜₃ G]
  {σ₁₃ : 𝕜 →+* 𝕜₃} [RingHomIsometric σ₁₃]

/-- The sum `∑ i ∈ s, A (u i) (v i)` of a continuous map `A`, semilinear in each argument with
respect to isometric scalar homomorphisms (for instance sesquilinear), is bounded by
`‖A‖ * ∑ i ∈ s, ‖u i‖ * ‖v i‖`. When `u = v` is a finite orthonormal basis and `s` indexes the
whole basis, the bound is the dimension times `‖A‖`. -/
theorem norm_sum_apply_apply_le {σ₂₃ : 𝕜₂ →+* 𝕜₃} [RingHomIsometric σ₂₃] {ι : Type*}
    (s : Finset ι) (A : E →SL[σ₁₃] F →SL[σ₂₃] G) (u : ι → E) (v : ι → F) :
    ‖∑ i ∈ s, A (u i) (v i)‖ ≤ ‖A‖ * ∑ i ∈ s, ‖u i‖ * ‖v i‖ := by
  rw [Finset.mul_sum]
  exact norm_sum_le_of_le s fun i _ ↦ (A.le_opNorm₂ (u i) (v i)).trans_eq (mul_assoc _ _ _)

/-- A Young-type bound for a continuous map `B` of two variables, semilinear in each argument with
respect to isometric scalar homomorphisms: for every `c > 0`,
`‖B u v‖ ≤ ‖B‖ * ((c⁻¹ * ‖u‖ ^ 2 + c * ‖v‖ ^ 2) / 2)`. -/
theorem norm_apply_apply_le_mul_add_sq {σ₂₃ : 𝕜₂ →+* 𝕜₃} [RingHomIsometric σ₂₃]
    (B : E →SL[σ₁₃] F →SL[σ₂₃] G) {c : ℝ} (hc : 0 < c) (u : E) (v : F) :
    ‖B u v‖ ≤ ‖B‖ * ((c⁻¹ * ‖u‖ ^ 2 + c * ‖v‖ ^ 2) / 2) := by
  refine (B.le_opNorm₂ _ _).trans ?_
  rw [mul_assoc]
  gcongr
  have h := two_mul_le_add_mul_sq (a := ‖u‖) (b := ‖v‖) (inv_pos.2 hc)
  rw [inv_inv] at h
  linarith

end Semilinear₂

section SeminormedSesq

variable {𝕜 V : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- The diagonal real part of a bounded sesquilinear (or bilinear) form `a` is bounded in absolute
value by `‖a‖ * ‖u‖ ^ 2`. -/
theorem abs_re_apply_self_le {σ₁ σ₂ : 𝕜 →+* 𝕜} [RingHomIsometric σ₁] [RingHomIsometric σ₂]
    (a : V →SL[σ₁] V →SL[σ₂] 𝕜) (u : V) :
    |RCLike.re (a u u)| ≤ ‖a‖ * ‖u‖ ^ 2 :=
  (RCLike.abs_re_le_norm (a u u)).trans ((a.le_opNorm₂ u u).trans_eq (by ring))

/-- The diagonal square-root expression `√(RCLike.re (a u u))` of a continuous map
`a : V →SL[σ₁] V →SL[σ₂] 𝕜` with isometric `σ₂` is bounded above by `√‖a‖ * ‖u‖`. -/
theorem sqrt_re_apply_self_le_mul_norm {σ₁ σ₂ : 𝕜 →+* 𝕜} [RingHomIsometric σ₂]
    (a : V →SL[σ₁] V →SL[σ₂] 𝕜) (u : V) :
    Real.sqrt (RCLike.re (a u u)) ≤ Real.sqrt ‖a‖ * ‖u‖ := by
  rcases eq_or_ne (a u u) 0 with h0 | hne
  · simp only [h0, map_zero, Real.sqrt_zero]
    positivity
  have hcont : Continuous σ₁ := by
    have h : Continuous fun c : 𝕜 ↦ a (c • u) u * (a u u)⁻¹ := by fun_prop
    exact h.congr fun c ↦ by simp [map_smulₛₗ, mul_inv_cancel_right₀ hne]
  have hreal (r : ℝ) : σ₁ (r : 𝕜) = (r : 𝕜) := by
    simpa [RCLike.real_smul_eq_coe_mul] using map_real_smul σ₁ hcont r 1
  have hI : σ₁ RCLike.I = RCLike.I ∨ σ₁ RCLike.I = -RCLike.I := by
    rcases RCLike.I_mul_I_ax (K := 𝕜) with hI | hI
    · exact Or.inl (by simp [hI])
    · exact sq_eq_sq_iff_eq_or_eq_neg.mp <| by
        rw [sq, ← map_mul, hI, map_neg, map_one, sq, hI]
  have : RingHomIsometric σ₁ := ⟨fun {z} ↦ by
    rw [← RCLike.re_add_im z, map_add, map_mul, hreal, hreal]
    rcases hI with hI | hI
    · rw [hI]
    · rw [hI, mul_neg, ← sub_eq_add_neg, ← RCLike.conj_eq_re_sub_im, RCLike.norm_conj,
        RCLike.re_add_im]⟩
  rw [← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_mul' _ (sq_nonneg _)]
  exact Real.sqrt_le_sqrt ((le_abs_self _).trans (a.abs_re_apply_self_le u))

end SeminormedSesq

/-- A continuous bilinear form `A` that is nonpositive on the diagonal of the kernel of `η`, with
`‖A‖ ≤ N ‖η‖ ^ 2`, satisfies `A ξ ξ ≤ 8 N ‖η‖ ‖ξ‖ |η ξ|`. -/
theorem apply_self_le_of_nonpos_on_ker {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E →L[ℝ] ℝ) (η : StrongDual ℝ E) (hA : ∀ ξ, η ξ = 0 → A ξ ξ ≤ 0) {N : ℝ}
    (hN : ‖A‖ ≤ N * ‖η‖ ^ 2) (ξ : E) : A ξ ξ ≤ 8 * N * ‖η‖ * ‖ξ‖ * |η ξ| := by
  rcases eq_or_ne η 0 with rfl | hη
  · simpa using hA ξ (by simp)
  have hη0 : 0 < ‖η‖ := norm_pos_iff.2 hη
  obtain ⟨v, hv1, hv⟩ := η.exists_lt_apply_of_lt_opNorm (half_lt_self hη0)
  have hηv : η v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv; linarith
  set w := (η v)⁻¹ • v
  have hw1 : η w = 1 := by simp [w, hηv]
  have hw : ‖w‖ ≤ 2 / ‖η‖ := by
    rw [norm_smul, norm_inv, le_div_iff₀ hη0]
    calc ‖η v‖⁻¹ * ‖v‖ * ‖η‖ ≤ ‖η v‖⁻¹ * 1 * ‖η‖ := by gcongr
      _ = ‖η‖ / ‖η v‖ := by ring
      _ ≤ 2 := (div_le_iff₀ (norm_pos_iff.2 hηv)).2 (by linarith)
  set ξ' := ξ - η ξ • w
  have hξ' : η ξ' = 0 := by simp [ξ', hw1]
  have hd : ξ = ξ' + η ξ • w := by simp [ξ']
  have hexp : A ξ ξ = A ξ' ξ' + η ξ * (A ξ w + A w ξ') := by
    calc A ξ ξ = A (ξ' + η ξ • w) (ξ' + η ξ • w) := by rw [← hd]
      _ = A ξ' ξ' + η ξ * (A (ξ' + η ξ • w) w + A w ξ') := by
          simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
          ring
      _ = A ξ' ξ' + η ξ * (A ξ w + A w ξ') := by rw [← hd]
  have hηξ : |η ξ| * ‖w‖ ≤ 2 * ‖ξ‖ :=
    calc |η ξ| * ‖w‖ ≤ ‖η‖ * ‖ξ‖ * (2 / ‖η‖) := by
          gcongr
          exact η.le_opNorm ξ
      _ = 2 * ‖ξ‖ := by field_simp
  have hξ'n : ‖ξ'‖ ≤ 3 * ‖ξ‖ :=
    calc ‖ξ'‖ ≤ ‖ξ‖ + ‖η ξ • w‖ := norm_sub_le _ _
      _ = ‖ξ‖ + |η ξ| * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 3 * ‖ξ‖ := by linarith
  have hAw : ‖A‖ * ‖w‖ ≤ 2 * N * ‖η‖ :=
    calc ‖A‖ * ‖w‖ ≤ N * ‖η‖ ^ 2 * (2 / ‖η‖) := by gcongr; exact (norm_nonneg A).trans hN
      _ = 2 * N * ‖η‖ := by field_simp
  have h1 : |A ξ w + A w ξ'| ≤ ‖A‖ * ‖w‖ * (4 * ‖ξ‖) :=
    calc |A ξ w + A w ξ'| ≤ ‖A‖ * ‖ξ‖ * ‖w‖ + ‖A‖ * ‖w‖ * ‖ξ'‖ :=
          (abs_add_le _ _).trans (add_le_add (A.le_opNorm₂ ξ w) (A.le_opNorm₂ w ξ'))
      _ ≤ ‖A‖ * ‖w‖ * (4 * ‖ξ‖) := by
        nlinarith [mul_le_mul_of_nonneg_left hξ'n (mul_nonneg (norm_nonneg A) (norm_nonneg w))]
  calc A ξ ξ ≤ |η ξ| * |A ξ w + A w ξ'| := by
        rw [hexp, ← abs_mul]
        linarith [hA ξ' hξ', le_abs_self (η ξ * (A ξ w + A w ξ'))]
    _ ≤ |η ξ| * (2 * N * ‖η‖ * (4 * ‖ξ‖)) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = 8 * N * ‖η‖ * ‖ξ‖ * |η ξ| := by ring

section Comp

variable {𝕜 E E' E'' F F' G H : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F']
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
  [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- The operator norm of a bilinear map composed with two linear maps is at most the product of
the three operator norms. -/
theorem norm_bilinearComp_le (f : E →L[𝕜] F →L[𝕜] G) (g : E' →L[𝕜] E) (h : F' →L[𝕜] F) :
    ‖f.bilinearComp g h‖ ≤ ‖f‖ * ‖g‖ * ‖h‖ :=
  (f.bilinearComp g h).opNorm_le_bound₂ (by positivity) fun x y => by
    rw [bilinearComp_apply]
    calc ‖f (g x) (h y)‖ ≤ ‖f‖ * ‖g x‖ * ‖h y‖ := f.le_opNorm₂ _ _
      _ ≤ ‖f‖ * (‖g‖ * ‖x‖) * (‖h‖ * ‖y‖) := by
        gcongr
        exacts [g.le_opNorm x, h.le_opNorm y]
      _ = ‖f‖ * ‖g‖ * ‖h‖ * ‖x‖ * ‖y‖ := by ring

/-- Precomposing a continuous bilinear map with linear isometries does not increase its norm. -/
theorem norm_bilinearComp_linearIsometry_le (f : E →L[𝕜] F →L[𝕜] G)
    (e : E' →ₗᵢ[𝕜] E) (e' : F' →ₗᵢ[𝕜] F) :
    ‖f.bilinearComp e.toContinuousLinearMap e'.toContinuousLinearMap‖ ≤ ‖f‖ := by
  refine (f.norm_bilinearComp_le _ _).trans ?_
  simpa only [mul_one] using
    mul_le_mul (mul_le_mul_of_nonneg_left e.norm_toContinuousLinearMap_le (norm_nonneg f))
      e'.norm_toContinuousLinearMap_le (norm_nonneg _) (mul_nonneg (norm_nonneg f) zero_le_one)

/-- The bilinear map `(h, k) ↦ B h k • c` has norm at most `‖c‖ ‖B‖`. -/
theorem norm_smulRightL_flip_comp_le (c : H) (B : E →L[𝕜] StrongDual 𝕜 E'') :
    ‖((StrongDual.smulRightL 𝕜 E'' H).flip c).comp B‖ ≤ ‖c‖ * ‖B‖ := by
  refine (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine (le_opNorm _ c).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [opNorm_flip]
  exact norm_smulRightL_le

end Comp

section ToLinearMap₁₂Flip

variable {𝕜 𝕜₂ 𝕜₃ : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  [NontriviallyNormedField 𝕜₃] {σ₁₃ : 𝕜 →+* 𝕜₃} {σ₂₃ : 𝕜₂ →+* 𝕜₃}
  [RingHomIsometric σ₁₃] [RingHomIsometric σ₂₃]
  {E F G : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsNormableSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜₂ F] [TopologicalSpace F] [IsNormableSpace 𝕜₂ F]
  [AddCommGroup G] [Module 𝕜₃ G] [TopologicalSpace G] [IsNormableSpace 𝕜₃ G]
  [IsTopologicalAddGroup G]

/-- Forgetting continuity commutes with transposing the arguments. -/
@[simp]
theorem toLinearMap₁₂_flip (L : E →SL[σ₁₃] F →SL[σ₂₃] G) :
    toLinearMap₁₂ L.flip = (toLinearMap₁₂ L).flip :=
  LinearMap.ext₂ fun _ _ ↦ by
    simp only [toLinearMap₁₂_apply_apply_apply, LinearMap.flip_apply, flip_apply]

end ToLinearMap₁₂Flip

section ToLinearMap₁₂BilinearComp

variable {𝕜 𝕜₂ 𝕜₃ 𝕜₁' 𝕜₂' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  [NontriviallyNormedField 𝕜₃] [NontriviallyNormedField 𝕜₁'] [NontriviallyNormedField 𝕜₂']
  {σ₁₃ : 𝕜 →+* 𝕜₃} {σ₂₃ : 𝕜₂ →+* 𝕜₃} {σ₁' : 𝕜₁' →+* 𝕜} {σ₁₃' : 𝕜₁' →+* 𝕜₃}
  {σ₂' : 𝕜₂' →+* 𝕜₂} {σ₂₃' : 𝕜₂' →+* 𝕜₃} [RingHomCompTriple σ₁' σ₁₃ σ₁₃']
  [RingHomCompTriple σ₂' σ₂₃ σ₂₃'] [RingHomIsometric σ₂₃] [RingHomIsometric σ₁₃']
  [RingHomIsometric σ₂₃']
  {E F G E' F' : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜₂ F] [TopologicalSpace F] [IsNormableSpace 𝕜₂ F]
  [AddCommGroup G] [Module 𝕜₃ G] [TopologicalSpace G] [IsNormableSpace 𝕜₃ G]
  [IsTopologicalAddGroup G]
  [AddCommGroup E'] [Module 𝕜₁' E'] [TopologicalSpace E'] [IsNormableSpace 𝕜₁' E']
  [AddCommGroup F'] [Module 𝕜₂' F'] [TopologicalSpace F'] [IsNormableSpace 𝕜₂' F']

/-- Forgetting continuity commutes with precomposition in both arguments: the continuous pullback
`L.bilinearComp f g` becomes the algebraic pullback `(L.comp f).compl₂ g`. For linear maps this is
`L.compl₁₂ f g`, by definition of `LinearMap.compl₁₂`. -/
@[simp]
theorem toLinearMap₁₂_bilinearComp (L : E →SL[σ₁₃] F →SL[σ₂₃] G) (f : E' →SL[σ₁'] E)
    (g : F' →SL[σ₂'] F) :
    toLinearMap₁₂ (L.bilinearComp f g) =
      ((toLinearMap₁₂ L).comp (f : E' →ₛₗ[σ₁'] E)).compl₂ (g : F' →ₛₗ[σ₂'] F) :=
  LinearMap.ext₂ fun _ _ ↦ by
    simp only [toLinearMap₁₂_apply_apply_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
      bilinearComp_apply, coe_coe]

end ToLinearMap₁₂BilinearComp

section ToBilinFormBilinearComp

variable {𝕜 V W : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [SeminormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- Forgetting continuity commutes with pulling a form back: the continuous pull-back
`B.bilinearComp f g` of a form `B`, read as a bilinear form, is the pull-back
`B.toBilinForm.compl₁₂ f g` of the bilinear form of `B`. -/
theorem toBilinForm_bilinearComp (B : V →L[𝕜] V →L[𝕜] 𝕜) (f g : W →L[𝕜] V) :
    (B.bilinearComp f g).toBilinForm = B.toBilinForm.compl₁₂ (f : W →ₗ[𝕜] V) (g : W →ₗ[𝕜] V) :=
  LinearMap.ext₂ fun _ _ ↦ by simp

/-- Forgetting continuity commutes with negation of a continuous bilinear form. -/
@[simp]
theorem toBilinForm_neg (B : V →L[𝕜] V →L[𝕜] 𝕜) : (-B).toBilinForm = -B.toBilinForm :=
  map_neg toLinearMap₁₂ B

/-- Forgetting continuity commutes with scalar multiplication of a continuous bilinear form. -/
@[simp]
theorem toBilinForm_smul (c : 𝕜) (B : V →L[𝕜] V →L[𝕜] 𝕜) :
    (c • B).toBilinForm = c • B.toBilinForm :=
  map_smul toLinearMap₁₂ c B

end ToBilinFormBilinearComp

end ContinuousLinearMap

section BilinearComp

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {X V W F G F' : Type*} [TopologicalSpace X]
  [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [SeminormedAddCommGroup W] [NormedSpace 𝕜 W]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
  [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {c : X → V →L[𝕜] W →L[𝕜] F'}

/-- Pulling back a continuous family of bilinear maps along fixed trial maps preserves
continuity on a set. All spaces need only seminorms. -/
theorem ContinuousOn.bilinearComp {s : Set X} (hc : ContinuousOn c s)
    (e : F →L[𝕜] V) (f : G →L[𝕜] W) :
    ContinuousOn (fun r ↦ (c r).bilinearComp e f) s := by
  simpa only [Function.comp_def, ContinuousLinearMap.bilinearCompL_apply] using
    (ContinuousLinearMap.bilinearCompL (G := F') e f).continuous.comp_continuousOn hc

/-- Pulling back a continuous family of bilinear maps along fixed trial maps preserves
continuity. All spaces need only seminorms. -/
theorem Continuous.bilinearComp (hc : Continuous c)
    (e : F →L[𝕜] V) (f : G →L[𝕜] W) :
    Continuous (fun r ↦ (c r).bilinearComp e f) :=
  continuousOn_univ.mp (hc.continuousOn.bilinearComp e f)

end BilinearComp

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {V W G : Type*} [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [SeminormedAddCommGroup W] [NormedSpace 𝕜 W] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Pulling back each value of a continuous family `f` of multilinear maps valued in bilinear
maps, both in its arguments and in its values, along a continuous linear map `u` gives a
continuous family. Applied to iterated derivatives of a family of bilinear forms, this is the
pullback of all their coordinate derivatives along `u`. -/
theorem Continuous.pullbackBilinL_compContinuousMultilinearMap {X ι : Type*} [TopologicalSpace X]
    {f : X → ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ V) (V →L[𝕜] V →L[𝕜] G)} (hf : Continuous f)
    (u : W →L[𝕜] V) :
    Continuous fun x ↦ (ContinuousLinearMap.pullbackBilinL u).compContinuousMultilinearMap
      ((f x).compContinuousLinearMap fun _ ↦ u) :=
  ((ContinuousLinearMap.compContinuousMultilinearMapL 𝕜 (fun _ : ι ↦ W) _ _
    (ContinuousLinearMap.pullbackBilinL u)).continuous.comp
    ((ContinuousMultilinearMap.compContinuousLinearMapL fun _ ↦ u).continuous.comp hf) :)

namespace TauCeti

/-- **Koszul's formula as an estimate.** Let `S` be a symmetric bilinear map and `B` a symmetric
function of two vectors, coercive with constant `m > 0`, and let `L` be a linear map with right
inverses of norm at most `k`. If `D a b c = B (S a b) (L c) + B (L b) (S a c)` and
`|D a b c| ≤ κ ‖a‖ ‖b‖ ‖c‖`, then `‖S‖ ≤ 3 k κ / (2 m)`. Indeed
`2 B (S a b) (L c) = D a b c + D b a c - D c a b`, as for the Christoffel symbols of a metric in
terms of its derivatives; take `c` with `L c = S a b`. -/
theorem opNorm_le_of_abs_le_of_coercive {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E →L[ℝ] E} {S : E →L[ℝ] E →L[ℝ] E} {B : E → E → ℝ}
    {D : E → E → E → ℝ} {m k κ : ℝ} (hm : 0 < m) (hk : 0 ≤ k) (hκ : 0 ≤ κ)
    (hS : ∀ a b, S a b = S b a) (hB : ∀ u v, B u v = B v u)
    (hD : ∀ a b c, D a b c = B (S a b) (L c) + B (L b) (S a c))
    (hDκ : ∀ a b c, |D a b c| ≤ κ * ‖a‖ * ‖b‖ * ‖c‖) (hBm : ∀ v, m * ‖v‖ ^ 2 ≤ B v v)
    (hL : ∀ v, ∃ c, L c = v ∧ ‖c‖ ≤ k * ‖v‖) :
    ‖S‖ ≤ 3 * k * κ / (2 * m) := by
  refine S.opNorm_le_bound₂ (by positivity) fun a b ↦ ?_
  obtain ⟨c, hc, hck⟩ := hL (S a b)
  have hkoszul : 2 * B (S a b) (S a b) = D a b c + D b a c - D c a b := by
    rw [hD, hD, hD, hS b a, hS c a, hS c b, hB (L b) (S a c), hc]
    ring
  have h1 : 2 * m * ‖S a b‖ ^ 2 ≤ 3 * k * κ * ‖a‖ * ‖b‖ * ‖S a b‖ := by
    have hD₁ := abs_le.1 (hDκ a b c)
    have hD₂ := abs_le.1 (hDκ b a c)
    have hD₃ := abs_le.1 (hDκ c a b)
    have hc' : κ * ‖a‖ * ‖b‖ * ‖c‖ ≤ κ * ‖a‖ * ‖b‖ * (k * ‖S a b‖) := by gcongr
    nlinarith [hBm (S a b)]
  rcases (norm_nonneg (S a b)).eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right ?_ hpos
    nlinarith

end TauCeti
