/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.BaseChange.Hom
public import TauCeti.Algebra.Lie.Current.Derivation
public import TauCeti.Algebra.Lie.RestrictScalars

/-!
# Lifting loop automorphisms to the residue central extension

Let `Φ` be an invariant symmetric bilinear form on a Lie algebra `L` over a commutative ring `R`,
and let `ĝ = L((t)) ⊕ R K` be the residue central extension of the formal currents
`L((t)) = R⸨X⸩ ⊗[R] L`, sheared by the cocycle `c(u, v) = Res(f dg) Φ(x, y)` on
`u = f ⊗ x`, `v = g ⊗ y`. A loop `g ∈ G(R((t)))` acts on currents by the adjoint action `Ad g`,
which need not preserve `c`, even if it preserves `Φ`, because it need not commute with `d/dt`:

`d/dt (Ad g u) = Ad g (d/dt u) + ⁅dlog g, Ad g u⁆`, where `dlog g = (dg) g⁻¹`.

This file isolates the two properties of the pair `(Ad g, dlog g)` that the lift of `Ad g` to `ĝ`
needs, and constructs the lift from them. Let `B(f ⊗ x, g ⊗ y) = Res(f g dt) Φ(x, y)` be the
**residue product pairing** (`TauCeti.CurrentAlgebra.residueProductPairing`), so that
`c(u, v) = B(u, d/dt v)` (`TauCeti.CurrentAlgebra.residuePairing_eq_residueProductPairing`); it is
invariant when `Φ` is (`TauCeti.CurrentAlgebra.lieInvariant_residueProductPairing`). A Lie
automorphism `φ` of the currents and a current `θ` form a **Maurer–Cartan pair**
(`TauCeti.CurrentAlgebra.IsMaurerCartanPair`) if `φ` preserves `B` and
`d/dt ∘ φ = φ ∘ d/dt + ad θ ∘ φ`. Then

`c(φ u, φ v) = c(u, v) - B(θ, φ ⁅u, v⁆)`

(`TauCeti.CurrentAlgebra.residuePairing_map_map`), so `φ` lifts to the Lie automorphism

`u + a K ↦ φ u + (a - B(θ, φ u)) K`

of `ĝ` (`TauCeti.CurrentAlgebra.maurerCartanLiftEquiv`). For the level `κ = -Φ` this is the affine
lift `g · (u + a K) = Ad g u + (a + Res κ(dlog g, Ad g u)) K` of a loop which preserves `B`, with
`Res κ(dlog g, Ad g u) = Res κ(g⁻¹ dg, u)`. It fixes `K` and lies over `φ`.

Maurer–Cartan pairs form a group under `(φ₁, θ₁) (φ₂, θ₂) = (φ₁ φ₂, θ₁ + φ₁ θ₂)`, which is the
crossed-homomorphism law `dlog (g h) = dlog g + Ad g (dlog h)`, with unit `(1, 0)` and inverse
`(φ⁻¹, -φ⁻¹ θ)`, and the lift is compatible with this group law
(`TauCeti.CurrentAlgebra.maurerCartanLiftEquiv_mul`,
`TauCeti.CurrentAlgebra.maurerCartanLiftEquiv_one`,
`TauCeti.CurrentAlgebra.maurerCartanLiftEquiv_inv`). With `θ = 0`, for automorphisms commuting
with `d/dt`, such as constant loops, the lift has no central correction. At the other extreme, the
identity and `θ` form a Maurer–Cartan pair exactly when `θ` is central
(`TauCeti.CurrentAlgebra.isMaurerCartanPair_one_iff`). For `θ = t⁻¹ ⊗ z` with `z ∈ L` central, the
lift acts on the constant currents by `1 ⊗ y ↦ 1 ⊗ y - Φ(z, y) K`. An example is the loop `t^λ` of a
cocharacter `λ` of a torus, acting on the currents in the Lie algebra of the torus, with `z = dλ(1)`
(`TauCeti.CurrentAlgebra.maurerCartanLiftEquiv_ofProd_one_tmul_of_mem_center`).

The actions of a group given by Maurer–Cartan pairs are treated in
`TauCeti.Algebra.Lie.Current.MaurerCartan.Action`.

Nothing here needs `R` to be a field, `L` to be finite-dimensional or `Φ` to be nondegenerate.

## Main definitions

* `TauCeti.CurrentAlgebra.IsMaurerCartanPair`: `φ` preserves the residue product pairing and
  `θ` measures its failure to commute with `d/dt`.
* `TauCeti.CurrentAlgebra.maurerCartanLiftEquiv`: the lift of a Maurer–Cartan pair to the residue
  central extension.

## Main results

* `TauCeti.CurrentAlgebra.residuePairing_map_map`: the change of the residue cocycle under the
  automorphism of a Maurer–Cartan pair.
* `TauCeti.CurrentAlgebra.IsMaurerCartanPair.mul`, `TauCeti.CurrentAlgebra.IsMaurerCartanPair.inv`:
  Maurer–Cartan pairs are closed under the crossed-homomorphism product and inverse.
* `TauCeti.CurrentAlgebra.IsMaurerCartanPair.conj_baseChange`: transport of Maurer–Cartan pairs
  along an isomorphism of Lie algebras.
* `TauCeti.CurrentAlgebra.IsMaurerCartanPair.map_vectorFieldDerivation`: the conjugate of a vector
  field on currents by the automorphism of a Maurer–Cartan pair.
* `TauCeti.CurrentAlgebra.maurerCartanLiftEquiv_mul`: the lift of a product is the product of the
  lifts.
* `TauCeti.CurrentAlgebra.maurerCartanLiftEquiv_vectorFieldExtensionDerivation`: the conjugate of a
  vector field on the residue central extension by the lift.
* `TauCeti.CurrentAlgebra.maurerCartanLiftEquiv_ofProd_of_eq_single_tmul`: the lift on modes, for
  `θ = t⁻¹ ⊗ z`.
* `TauCeti.CurrentAlgebra.isMaurerCartanPair_one_iff`: `(1, θ)` is a Maurer–Cartan pair exactly
  when `θ` is central.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3, for the affine Kac–Moody algebra and the action of the loop group on it.
* V. G. Kac, *Infinite-Dimensional Lie Algebras*, 3rd ed., Chapter 7, for the residue cocycle of
  the affine central extension.
-/

public section

noncomputable section

open scoped LaurentSeries TensorProduct
open LieAlgebra LieModule.Cohomology
open LieAlgebra.ofTwoCocycle (centralElement)

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

variable {R L : Type*} [CommRing R]

local notation "C" => currentAlgebra R L
local notation "Z" => TrivialLieModule R C R

variable [LieRing L] [LieAlgebra R L]

/-! ### Maurer–Cartan pairs -/

section MaurerCartan

variable (Φ : LinearMap.BilinForm R L)

/-- A Lie automorphism `φ` of the formal currents and a current `θ` form a **Maurer–Cartan pair**
for `Φ` if `φ` preserves the residue product pairing `Res(f g dt) Φ(x, y)` and `θ` measures the
failure of `φ` to commute with `d/dt`: `d/dt (φ v) = φ (d/dt v) + ⁅θ, φ v⁆`.

The adjoint action `Ad g` of a loop `g`, with the right logarithmic derivative `θ = (dg) g⁻¹`, is
the motivating example: these are the properties of `(Ad g, dlog g)` from which the action of `g`
on the residue central extension is built. -/
structure IsMaurerCartanPair (φ : C ≃ₗ⁅R⁆ C) (θ : C) : Prop where
  /-- `φ` preserves the residue product pairing. -/
  residueProductPairing_map_map : ∀ u v,
    residueProductPairing R L Φ (φ u) (φ v) = residueProductPairing R L Φ u v
  /-- The derivative of `φ v` is `φ (d/dt v) + ⁅θ, φ v⁆`. -/
  vectorFieldDerivation_one_apply : ∀ v,
    vectorFieldDerivation R L 1 (φ v) = φ (vectorFieldDerivation R L 1 v) + ⁅θ, φ v⁆

namespace IsMaurerCartanPair

variable {Φ}

/-- The identity with the zero current is a Maurer–Cartan pair. -/
theorem one : IsMaurerCartanPair Φ 1 (0 : C) where
  residueProductPairing_map_map _ _ := by simp only [one_apply_eq_self]
  vectorFieldDerivation_one_apply _ := by simp [LieEquiv.one_eq_refl]

/-- Maurer–Cartan pairs are closed under the crossed-homomorphism product
`(φ₁, θ₁) (φ₂, θ₂) = (φ₁ φ₂, θ₁ + φ₁ θ₂)`, the law `dlog (g h) = dlog g + Ad g (dlog h)`. -/
theorem mul {φ₁ φ₂ : C ≃ₗ⁅R⁆ C} {θ₁ θ₂ : C} (h₁ : IsMaurerCartanPair Φ φ₁ θ₁)
    (h₂ : IsMaurerCartanPair Φ φ₂ θ₂) : IsMaurerCartanPair Φ (φ₁ * φ₂) (θ₁ + φ₁ θ₂) where
  residueProductPairing_map_map u v := by
    simp only [mul_apply_eq_comp, h₁.residueProductPairing_map_map,
      h₂.residueProductPairing_map_map]
  vectorFieldDerivation_one_apply v := by
    simp only [mul_apply_eq_comp, h₁.vectorFieldDerivation_one_apply,
      h₂.vectorFieldDerivation_one_apply, map_add, LieEquiv.map_lie, add_lie]
    abel

/-- The inverse of a Maurer–Cartan pair `(φ, θ)` is `(φ⁻¹, -φ⁻¹ θ)`. -/
theorem inv {φ : C ≃ₗ⁅R⁆ C} {θ : C} (h : IsMaurerCartanPair Φ φ θ) :
    IsMaurerCartanPair Φ φ⁻¹ (-φ⁻¹ θ) where
  residueProductPairing_map_map u v := by
    rw [← h.residueProductPairing_map_map]
    simp
  vectorFieldDerivation_one_apply v := by
    have hv := congrArg φ.symm (h.vectorFieldDerivation_one_apply (φ.symm v))
    rw [map_add, LieEquiv.symm_apply_apply, LieEquiv.map_lie, LieEquiv.symm_apply_apply,
      LieEquiv.apply_symm_apply] at hv
    rw [LieEquiv.coe_inv, hv, neg_lie]
    abel

/-- **Transport of Maurer–Cartan pairs.** An isomorphism `e : L ≃ L'` carries a Maurer–Cartan pair
`(φ, θ)` for the pullback along `e` of a form `Ψ` on `L'` to the Maurer–Cartan pair
`(e φ e⁻¹, e θ)` for `Ψ`. -/
theorem conj_baseChange {L' : Type*} [LieRing L'] [LieAlgebra R L'] {Ψ : LinearMap.BilinForm R L'}
    (e : L ≃ₗ⁅R⁆ L') {φ : C ≃ₗ⁅R⁆ C} {θ : C}
    (h : IsMaurerCartanPair (Ψ.compl₁₂ (e : L →ₗ[R] L') (e : L →ₗ[R] L')) φ θ) :
    IsMaurerCartanPair Ψ (((e.baseChange R⸨X⸩).restrictScalars R).conj φ)
      (e.baseChange R⸨X⸩ θ) where
  residueProductPairing_map_map u v := by
    simp only [LieEquiv.conj_apply, LieEquiv.symm_restrictScalars, LieEquiv.restrictScalars_apply]
    rw [LieEquiv.baseChange_apply, LieEquiv.baseChange_apply,
      residueProductPairing_linearMap_baseChange, h.residueProductPairing_map_map,
      ← residueProductPairing_linearMap_baseChange, ← LieEquiv.baseChange_apply,
      ← LieEquiv.baseChange_apply, LieEquiv.apply_symm_apply, LieEquiv.apply_symm_apply]
  vectorFieldDerivation_one_apply v := by
    simp only [LieEquiv.conj_apply, LieEquiv.symm_restrictScalars, LieEquiv.restrictScalars_apply,
      ← LieEquiv.map_lie]
    rw [LieEquiv.baseChange_apply, vectorFieldDerivation_linearMap_baseChange,
      h.vectorFieldDerivation_one_apply, map_add, LieEquiv.baseChange_symm,
      LieEquiv.baseChange_apply _ e.symm, LieEquiv.baseChange_apply _ e.symm,
      vectorFieldDerivation_linearMap_baseChange, LieEquiv.baseChange_apply,
      LieEquiv.baseChange_apply]

section VectorField

variable {φ : currentAlgebra R L ≃ₗ⁅R⁆ currentAlgebra R L} {θ : currentAlgebra R L} {f : R⸨X⸩}

/-- **Conjugating a vector field on currents.** Let `(φ, θ)` be a Maurer–Cartan pair. If `φ`
commutes with multiplication by the Laurent series `f`, then `φ (f u') = f (φ u)' - ⁅f θ, φ u⁆`. -/
theorem map_vectorFieldDerivation (h : IsMaurerCartanPair Φ φ θ) (hf : ∀ u, φ (f • u) = f • φ u)
    (u : C) :
    φ (vectorFieldDerivation R L f u) = vectorFieldDerivation R L f (φ u) - ⁅f • θ, φ u⁆ := by
  have hv (v : C) : vectorFieldDerivation R L f v = f • vectorFieldDerivation R L 1 v := by
    rw [← vectorFieldDerivation_mul, mul_one]
  rw [hv, hf, hv, h.vectorFieldDerivation_one_apply, smul_add, smul_lie, add_sub_cancel_right]

/-- Let `(φ, θ)` be a Maurer–Cartan pair, and let `φ` commute with multiplication by `f`. Then
`B(θ, φ (f u')) = c(f θ, φ u)`, where `B` is the residue product pairing and `c(u, v) = B(u, v')` is
the residue pairing. The form `Φ` need not be invariant. -/
theorem residueProductPairing_map_vectorFieldDerivation (h : IsMaurerCartanPair Φ φ θ)
    (hf : ∀ u, φ (f • u) = f • φ u) (u : C) :
    residueProductPairing R L Φ θ (φ (vectorFieldDerivation R L f u)) =
      residuePairing R L Φ (f • θ) (φ u) := by
  obtain ⟨x, hx⟩ : ∃ x, φ x = f • θ := ⟨φ.symm (f • θ), φ.apply_symm_apply _⟩
  -- `φ` commutes with the derivative on `x`, because `⁅θ, f θ⁆ = 0`.
  have hx' : vectorFieldDerivation R L 1 (φ x) = φ (vectorFieldDerivation R L 1 x) := by
    rw [h.vectorFieldDerivation_one_apply, hx, lie_smul, lie_self, smul_zero, add_zero]
  have hv : vectorFieldDerivation R L f u = f • vectorFieldDerivation R L 1 u := by
    rw [← vectorFieldDerivation_mul, mul_one]
  -- So `φ` preserves `c(x, u)`, by integration by parts.
  have hc : residuePairing R L Φ (φ x) (φ u) = residuePairing R L Φ x u := by
    rw [← neg_inj, ← residueProductPairing_vectorFieldDerivation_one_left, hx',
      h.residueProductPairing_map_map, residueProductPairing_vectorFieldDerivation_one_left]
  calc residueProductPairing R L Φ θ (φ (vectorFieldDerivation R L f u))
      = residueProductPairing R L Φ (φ x) (φ (vectorFieldDerivation R L 1 u)) := by
        rw [hv, hf, ← residueProductPairing_smul_left_eq_smul_right, hx]
    _ = residuePairing R L Φ x u := by
        rw [h.residueProductPairing_map_map, residuePairing_eq_residueProductPairing]
    _ = residuePairing R L Φ (f • θ) (φ u) := by rw [← hc, hx]

end VectorField

end IsMaurerCartanPair

/-- The identity and a current `θ` form a Maurer–Cartan pair exactly when `θ` is central. For an
abelian Lie algebra, such as the Cartan subalgebra of a torus, every current is central: the loop
`t^λ` of a cocharacter `λ` acts trivially on the currents, with `dlog t^λ = λ t⁻¹`. -/
theorem isMaurerCartanPair_one_iff {θ : C} :
    IsMaurerCartanPair Φ 1 θ ↔ θ ∈ LieAlgebra.center R C := by
  rw [LieModule.mem_maxTrivSubmodule]
  refine ⟨fun h v ↦ ?_, fun h ↦ ⟨fun _ _ ↦ by simp only [one_apply_eq_self], fun v ↦ ?_⟩⟩
  · have hv := h.vectorFieldDerivation_one_apply v
    simp only [one_apply_eq_self, left_eq_add] at hv
    rw [← lie_skew, hv, neg_zero]
  · simp only [one_apply_eq_self]
    rw [← lie_skew, h, neg_zero, add_zero]

variable {Φ} (hΦ : Φ.lieInvariant L)

include hΦ in
/-- **The residue cocycle under a Maurer–Cartan pair.** If `(φ, θ)` is a Maurer–Cartan pair for an
invariant form `Φ`, then the residue pairing `c(u, v) = Res(f dg) Φ(x, y)` satisfies
`c(φ u, φ v) = c(u, v) - B(θ, φ ⁅u, v⁆)`, where `B` is the residue product pairing. -/
theorem residuePairing_map_map {φ : C ≃ₗ⁅R⁆ C} {θ : C} (h : IsMaurerCartanPair Φ φ θ) (u v : C) :
    residuePairing R L Φ (φ u) (φ v) =
      residuePairing R L Φ u v - residueProductPairing R L Φ θ (φ ⁅u, v⁆) := by
  have hB := lieInvariant_residueProductPairing _ _ hΦ
  -- Invariance moves `θ` out: `B(φ u, ⁅θ, φ v⁆) = -B(⁅θ, φ u⁆, φ v) = -B(θ, ⁅φ u, φ v⁆)`.
  have hθ : residueProductPairing R L Φ (φ u) ⁅θ, φ v⁆ =
      -residueProductPairing R L Φ θ ⁅φ u, φ v⁆ := by
    have h₁ := hB θ (φ u) (φ v)
    rw [← lie_skew, map_neg, LinearMap.neg_apply] at h₁
    linear_combination h₁ + hB (φ u) θ (φ v)
  rw [residuePairing_eq_residueProductPairing, residuePairing_eq_residueProductPairing,
    h.vectorFieldDerivation_one_apply, map_add, h.residueProductPairing_map_map, hθ,
    LieEquiv.map_lie, sub_eq_add_neg]

variable (hΦs : Φ.IsSymm)

local notation "cΦ" => twoCocycleOfBilinear R L Φ hΦ hΦs
local notation "EΦ" => LieAlgebra.ofTwoCocycle cΦ

variable (Φ) in
/-- The central correction `u ↦ -B(θ, φ u)` of the lift of a Maurer–Cartan pair `(φ, θ)`, as a
cochain with values in the trivial module `R`. -/
private def maurerCartanCorrection (φ : C ≃ₗ⁅R⁆ C) (θ : C) : C →ₗ[R] Z :=
  (TrivialLieModule.equiv R C R).symm.toLinearMap ∘ₗ
    (-(residueProductPairing R L Φ θ ∘ₗ φ.toLinearEquiv.toLinearMap))

omit hΦ in
@[simp]
private theorem maurerCartanCorrection_apply (φ : C ≃ₗ⁅R⁆ C) (θ u : C) :
    maurerCartanCorrection Φ φ θ u =
      (TrivialLieModule.equiv R C R).symm (-residueProductPairing R L Φ θ (φ u)) :=
  (rfl)

/-- **The lift of a Maurer–Cartan pair to the residue central extension**: the Lie automorphism
`u + a K ↦ φ u + (a - B(θ, φ u)) K`, where `B` is the residue product pairing. For a loop `g` and
the level `κ = -Φ` this is the affine action `Ad g u + (a + Res κ(dlog g, Ad g u)) K`. -/
def maurerCartanLiftEquiv {φ : C ≃ₗ⁅R⁆ C} {θ : C} (h : IsMaurerCartanPair Φ φ θ) : EΦ ≃ₗ⁅R⁆ EΦ :=
  ofTwoCocycle.mapEquivAdd cΦ φ (LinearEquiv.refl R Z) cΦ (maurerCartanCorrection Φ φ θ)
    fun u v ↦ by
      apply (TrivialLieModule.equiv R C R).injective
      simp [residuePairing_map_map hΦ h, sub_eq_add_neg]

variable {φ : currentAlgebra R L ≃ₗ⁅R⁆ currentAlgebra R L} {θ : currentAlgebra R L}
  (h : IsMaurerCartanPair Φ φ θ)

/-- In product coordinates the lift applies `φ` to the current and corrects the central
coordinate by `-B(θ, φ u)`. -/
@[simp]
theorem maurerCartanLiftEquiv_ofProd (u : C) (a : Z) :
    maurerCartanLiftEquiv hΦ hΦs h (ofProd cΦ (u, a)) =
      ofProd cΦ (φ u, a + (TrivialLieModule.equiv R C R).symm
        (-residueProductPairing R L Φ θ (φ u))) := by
  simp [maurerCartanLiftEquiv]

/-- Product coordinates of a transformed element of the extension. -/
@[simp]
theorem ofProd_symm_maurerCartanLiftEquiv (v : EΦ) :
    (ofProd cΦ).symm (maurerCartanLiftEquiv hΦ hΦs h v) =
      (φ ((ofProd cΦ).symm v).1, ((ofProd cΦ).symm v).2 + (TrivialLieModule.equiv R C R).symm
        (-residueProductPairing R L Φ θ (φ ((ofProd cΦ).symm v).1))) := by
  simp [maurerCartanLiftEquiv]

/-- **Conjugating a vector field on the residue central extension.** Let `(φ, θ)` be a Maurer–Cartan
pair, and let `φ` commute with multiplication by `f`. Then the lift `φ'` of the pair satisfies
`φ' ∘ δ_f ∘ φ'⁻¹ = δ_f + ad (-f θ + b K)`, for the derivation `δ_f` of `ĝ` defined by `f d/dt` and
every scalar `b`. -/
theorem maurerCartanLiftEquiv_vectorFieldExtensionDerivation {f : R⸨X⸩}
    (hf : ∀ u, φ (f • u) = f • φ u) (b : Z) (x : EΦ) :
    maurerCartanLiftEquiv hΦ hΦs h (vectorFieldExtensionDerivation Φ hΦ hΦs f x) =
      vectorFieldExtensionDerivation Φ hΦ hΦs f (maurerCartanLiftEquiv hΦ hΦs h x) +
        ⁅ofProd cΦ (-(f • θ), b), maurerCartanLiftEquiv hΦ hΦs h x⁆ := by
  obtain ⟨⟨u, z⟩, rfl⟩ := (ofProd cΦ).surjective x
  have hB := h.residueProductPairing_map_vectorFieldDerivation hf u
  have hd := h.map_vectorFieldDerivation hf u
  simp only [vectorFieldExtensionDerivation_ofProd, maurerCartanLiftEquiv_ofProd, hB]
  rw [bracket_ofTwoCocycle, hd, ← of_add]
  simp [sub_eq_add_neg, trivial_lie_zero]

/-- The lift lies over `φ`. -/
theorem proj_maurerCartanLiftEquiv (v : EΦ) :
    ofTwoCocycle.proj cΦ (maurerCartanLiftEquiv hΦ hΦs h v) = φ (ofTwoCocycle.proj cΦ v) :=
  ofTwoCocycle.proj_mapEquivAdd ..

/-- The lift sends a current `u` to `φ u - B(θ, φ u) K`. -/
theorem maurerCartanLiftEquiv_ofProd_zero (u : C) :
    maurerCartanLiftEquiv hΦ hΦs h (ofProd cΦ (u, 0)) =
      ofProd cΦ (φ u, 0) - residueProductPairing R L Φ θ (φ u) • centralElement cΦ := by
  rw [maurerCartanLiftEquiv_ofProd, ofTwoCocycle.ofProd_eq_add_smul_centralElement]
  simp [neg_smul, sub_eq_add_neg]

/-- The lift fixes the central element `K`. -/
@[simp]
theorem maurerCartanLiftEquiv_centralElement :
    maurerCartanLiftEquiv hΦ hΦs h (centralElement cΦ) = centralElement cΦ :=
  (ofProd cΦ).symm.injective (by simp)

/-- The lift of the unit pair `(1, 0)` is the identity. -/
@[simp]
theorem maurerCartanLiftEquiv_one :
    maurerCartanLiftEquiv hΦ hΦs (IsMaurerCartanPair.one (Φ := Φ)) = 1 :=
  LieEquiv.ext fun v ↦ (ofProd cΦ).symm.injective (by simp [LieEquiv.one_eq_refl])

/-- **The lift is multiplicative**: the lift of the product `(φ₁ φ₂, θ₁ + φ₁ θ₂)` of two
Maurer–Cartan pairs is the product of their lifts. -/
theorem maurerCartanLiftEquiv_mul {φ₁ φ₂ : C ≃ₗ⁅R⁆ C} {θ₁ θ₂ : C}
    (h₁ : IsMaurerCartanPair Φ φ₁ θ₁) (h₂ : IsMaurerCartanPair Φ φ₂ θ₂) :
    maurerCartanLiftEquiv hΦ hΦs (h₁.mul h₂) =
      maurerCartanLiftEquiv hΦ hΦs h₁ * maurerCartanLiftEquiv hΦ hΦs h₂ := by
  refine LieEquiv.ext fun v ↦ (ofProd cΦ).symm.injective ?_
  -- The central corrections add up because `φ₁` preserves the residue product pairing.
  have hB := h₁.residueProductPairing_map_map θ₂ (φ₂ ((ofProd cΦ).symm v).1)
  simp only [ofProd_symm_maurerCartanLiftEquiv, mul_apply_eq_comp, map_add,
    LinearMap.add_apply, hB, neg_add, Prod.mk.injEq, true_and]
  abel

/-- The lift of the inverse pair `(φ⁻¹, -φ⁻¹ θ)` is the inverse of the lift. -/
theorem maurerCartanLiftEquiv_inv :
    maurerCartanLiftEquiv hΦ hΦs h.inv = (maurerCartanLiftEquiv hΦ hΦs h)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← maurerCartanLiftEquiv_mul]
  refine LieEquiv.ext fun v ↦ (ofProd cΦ).symm.injective ?_
  simp [LieEquiv.one_eq_refl]

/-- The lift of a Maurer–Cartan pair depends only on the pair: equal pairs have equal lifts. -/
theorem maurerCartanLiftEquiv_congr {φ' : C ≃ₗ⁅R⁆ C} {θ' : C} (h' : IsMaurerCartanPair Φ φ' θ')
    (hφ : φ = φ') (hθ : θ = θ') :
    maurerCartanLiftEquiv hΦ hΦs h = maurerCartanLiftEquiv hΦ hΦs h' := by
  subst hφ hθ
  rfl

/-- **The lift on modes.** Let `θ = t⁻¹ ⊗ z`, and suppose that `φ` sends the current `u` to the mode
`s tᵐ ⊗ y`. Then the lift sends `u` to `s tᵐ ⊗ y`, minus `s Φ(z, y) K` if `m = 0`. -/
theorem maurerCartanLiftEquiv_ofProd_of_eq_single_tmul {z y : L} {u : C} {m : ℤ} {s : R}
    (hθ : θ = HahnSeries.single (-1) 1 ⊗ₜ z) (hu : φ u = HahnSeries.single m s ⊗ₜ y) :
    maurerCartanLiftEquiv hΦ hΦs h (ofProd cΦ (u, 0)) =
      ofProd cΦ (HahnSeries.single m s ⊗ₜ y, 0) -
        (if m = 0 then s * Φ z y else 0) • centralElement cΦ := by
  rw [maurerCartanLiftEquiv_ofProd_zero, hu, hθ, residueProductPairing_single_tmul_right,
    coeff_tmul]
  obtain rfl | hm := eq_or_ne m 0
  · simp
  · rw [HahnSeries.coeff_single_of_ne (by omega), ite_eq_right hm, zero_smul, map_zero,
      LinearMap.zero_apply, mul_zero]

/-- **Spectral flow.** For a central element `z` of `L` the current `t⁻¹ ⊗ z` is central, and the
lift of the pair `(1, t⁻¹ ⊗ z)` shifts the constant current `1 ⊗ y` by `-Φ(z, y) K`. If `L` is the
Lie algebra of a torus and `z = dλ(1)` for a cocharacter `λ` of the torus, then this is the pair of
the loop `t^λ`, which acts by `y ↦ y + κ(z, y) K` for the level `κ = -Φ`. -/
theorem maurerCartanLiftEquiv_ofProd_one_tmul_of_mem_center {z : L}
    (hz : z ∈ LieAlgebra.center R L) (y : L) :
    maurerCartanLiftEquiv hΦ hΦs
        ((isMaurerCartanPair_one_iff Φ).2 (tmul_mem_center (HahnSeries.single (-1) 1) hz))
        (ofProd cΦ (1 ⊗ₜ y, 0)) =
      ofProd cΦ (1 ⊗ₜ y, 0) - Φ z y • centralElement cΦ := by
  simpa using maurerCartanLiftEquiv_ofProd_of_eq_single_tmul hΦ hΦs (u := 1 ⊗ₜ y) (m := 0) (s := 1)
    ((isMaurerCartanPair_one_iff Φ).2 (tmul_mem_center (HahnSeries.single (-1) 1) hz)) rfl (by simp)

end MaurerCartan

end TauCeti.CurrentAlgebra
