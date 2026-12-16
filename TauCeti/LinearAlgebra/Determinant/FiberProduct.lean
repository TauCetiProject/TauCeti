/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.DirectSum
public import TauCeti.LinearAlgebra.Prod
public import TauCeti.LinearAlgebra.Prod.FiberProduct
public import TauCeti.LinearAlgebra.Determinant.Transverse
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.LinearAlgebra.Determinant.Exact.Naturality
import TauCeti.LinearAlgebra.ExteriorPower.Prod.Basic
import TauCeti.LinearAlgebra.Exact

/-!
# Determinant lines of transverse fibre products

Let `α : X → T` and `β : Y → T` be transverse linear maps of finite-dimensional vector spaces:
the map `(ξ, η) ↦ α ξ - β η` from `X × Y` onto `T` is surjective. Its kernel
`Q = {(ξ, η) | α ξ = β η}` is the fibre product `X ×_T Y`, and the short exact sequence
`0 → Q → X × Y → T → 0` identifies determinant lines. With the sign convention

`[X][Y] = (-1) ^ (dim Y · dim T) [Q][T]`

this gives the isomorphism

`det X ⊗ det Y ≃ det Q ⊗ det T`

(`TauCeti.detLineFiberProductEquiv`): the image `q ⊗ t` of `x ⊗ y` is characterized by
`q ∧ σ t = (-1) ^ (dim Y · dim T) x ∧ y` in the exterior algebra of `X × Y`, for any linear
section `σ` of `(ξ, η) ↦ α ξ - β η` (`TauCeti.detLineFiberProductEquiv_tmul_eq_tmul_iff`).
Informally, `det Q` is the formal product `det X ⊗ (det T)^∨ ⊗ det Y`, with the base cancelled
against the first factor. This is the determinant-line form of the orientation convention
`Orientation.fiberProduct`, and the tangent-space model of the determinant lines of spaces of
broken Morse–Bott trajectories `𝓜(C, E) ×_E 𝓜(E, D)`, which are fibre products over critical
submanifolds.

Exchanging the factors carries the fibre product of `α` and `β` to that of `β` and `α`, and on
determinant lines this costs the sign `(-1) ^ (dim X · dim Y + dim T · (dim X + dim Y) + dim T)`
(`TauCeti.rTensor_detLineCongr_detLineFiberProductEquiv`): `dim X · dim Y` is the Koszul sign of
exchanging `X` and `Y`, `dim T · (dim X + dim Y)` comes from the two conventions, and `dim T` from
the negation of the quotient map `(ξ, η) ↦ α ξ - β η`.

Iterated fibre products are associative with no sign (`TauCeti.detLineFiberProductEquiv_assoc`).
For further maps `γ : Y → S` and `δ : Z → S`, carry `x ⊗ y ⊗ z` through the left bracketing,
`x ⊗ y ↦ q₁ ⊗ t` and `q₁ ⊗ z ↦ r₁ ⊗ s`, and through the right bracketing, `y ⊗ z ↦ q₂ ⊗ s'` and
`x ⊗ q₂ ↦ r₂ ⊗ t'`. Then the reassociation `(X ×_T Y) ×_S Z ≃ X ×_T (Y ×_S Z)`
(`LinearMap.fiberProductAssoc`) carries `r₁ ⊗ s ⊗ t` to `r₂ ⊗ s' ⊗ t'`. These are the
determinant-line forms of `Orientation.map_fiberProduct_comm` and
`Orientation.map_fiberProduct_assoc`, and the linear input for determinant lines of iterated
broken strata `𝓜(C, E) ×_E 𝓜(E, F) ×_F 𝓜(F, D)` independent of bracketing.

The faces of a fibre product of manifolds with boundary are fibre products with a boundary face of
one factor, oriented outward first. On determinant lines this is the **boundary formula**

`∂(X ×_T Y) = (∂X) ×_T Y + (-1) ^ (dim X + dim T) X ×_T ∂Y`,

stated through the outward-first isomorphisms `TauCeti.detLineTransverseEquiv`, `a ↦ v ∧ a`, of
hyperplanes transverse to a vector. For a hyperplane `p` of `X` and a vector `v` of
`Q = X ×_T Y` with `v.1 ∉ p`, the hyperplane `p ×_T Y` of `Q` along `v` and the hyperplane `p` of
`X` along `v.1` intertwine the fibre product isomorphisms with no sign
(`TauCeti.rTensor_detLineTransverseEquiv_detLineFiberProductEquiv_left`). For a hyperplane `p` of
`Y` and `v.2 ∉ p` the sign is `(-1) ^ (dim X + dim T)`
(`TauCeti.rTensor_detLineTransverseEquiv_detLineFiberProductEquiv_right`): the outward vector moves
past `X`, and the convention `[X][Y] = (-1) ^ (dim Y · dim T) [Q][T]` changes by
`(-1) ^ dim T` as `dim Y` drops by one. In the exterior algebra of `X × Y`, the component of `v`
in the other factor drops out because it is killed by a top exterior power. These are the
determinant-line forms of `Orientation.transverse_fiberProduct_left` and
`Orientation.transverse_fiberProduct_right`.

## Main definitions

* `TauCeti.detLineFiberProductEquiv`: the isomorphism `det X ⊗ det Y ≃ det Q ⊗ det T` of a
  transverse fibre product.

## Main results

* `TauCeti.detLineShortExactEquiv_detLineFiberProductEquiv`: the defining identity
  `[X][Y] = (-1) ^ (dim Y · dim T) [Q][T]`.
* `TauCeti.detLineFiberProductEquiv_tmul_eq_tmul_iff`: the characterization of its values in the
  exterior algebra of `X × Y`.
* `TauCeti.rTensor_detLineCongr_detLineFiberProductEquiv`: the sign of exchanging the factors.
* `TauCeti.detLineFiberProductEquiv_assoc`: associativity of iterated fibre products.
* `TauCeti.rTensor_detLineTransverseEquiv_detLineFiberProductEquiv_left`,
  `TauCeti.rTensor_detLineTransverseEquiv_detLineFiberProductEquiv_right`: the boundary formula.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, Section 6.2 (fibre products of Morse–Bott trajectory spaces
  over critical submanifolds and their orientations).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 15
  (the outward-first orientation of the boundary of an oriented manifold).
-/

public section

noncomputable section

open Module TensorProduct

namespace TauCeti

variable {K X Y T : Type*} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup T] [Module K T] [FiniteDimensional K X] [FiniteDimensional K Y]
  [FiniteDimensional K T] {α : X →ₗ[K] T} {β : Y →ₗ[K] T}

/-- **The determinant line of a transverse fibre product.** For transverse `α : X → T` and
`β : Y → T`, the isomorphism `det X ⊗ det Y ≃ det Q ⊗ det T` for the fibre product
`Q = {(ξ, η) | α ξ = β η}`, defined by the convention `[X][Y] = (-1) ^ (dim Y · dim T) [Q][T]`,
where `[X][Y]` is `TauCeti.detLineProdEquiv` and `[Q][T]` is the subspace-first isomorphism
`TauCeti.detLineShortExactEquiv` of `0 → Q → X × Y → T → 0`
(`TauCeti.detLineShortExactEquiv_detLineFiberProductEquiv`). -/
def detLineFiberProductEquiv (h : Function.Surjective (α.coprod (-β))) :
    detLine K X ⊗[K] detLine K Y ≃ₗ[K]
      detLine K (LinearMap.ker (α.coprod (-β))) ⊗[K] detLine K T :=
  (detLineProdEquiv K X Y).trans
    ((LinearEquiv.smulOfUnit ((-1 : Kˣ) ^ (finrank K Y * finrank K T))).trans
      (detLineShortExactEquiv (Submodule.injective_subtype _)
        (LinearMap.exact_subtype_ker_map _) h).symm)

variable (h : Function.Surjective (α.coprod (-β)))

/-- **The defining identity of `TauCeti.detLineFiberProductEquiv`**,
`[X][Y] = (-1) ^ (dim Y · dim T) [Q][T]`: the subspace-first isomorphism of
`0 → Q → X × Y → T → 0` takes the image of `w` back to `(-1) ^ (dim Y · dim T)` times its image
in `det (X × Y)`. -/
@[simp]
theorem detLineShortExactEquiv_detLineFiberProductEquiv (w : detLine K X ⊗[K] detLine K Y) :
    detLineShortExactEquiv (Submodule.injective_subtype _) (LinearMap.exact_subtype_ker_map _) h
        (detLineFiberProductEquiv h w) =
      (-1 : K) ^ (finrank K Y * finrank K T) • detLineProdEquiv K X Y w := by
  simp [detLineFiberProductEquiv, LinearEquiv.smulOfUnit, Units.smul_def]

/-- `TauCeti.detLineFiberProductEquiv h w` is the unique `z` whose image under the subspace-first
isomorphism of `0 → Q → X × Y → T → 0` is `(-1) ^ (dim Y · dim T)` times the image of `w` in
`det (X × Y)`. -/
theorem detLineFiberProductEquiv_eq_iff (w : detLine K X ⊗[K] detLine K Y)
    (z : detLine K (LinearMap.ker (α.coprod (-β))) ⊗[K] detLine K T) :
    detLineFiberProductEquiv h w = z ↔
      detLineShortExactEquiv (Submodule.injective_subtype _) (LinearMap.exact_subtype_ker_map _)
          h z =
        (-1 : K) ^ (finrank K Y * finrank K T) • detLineProdEquiv K X Y w := by
  rw [← detLineShortExactEquiv_detLineFiberProductEquiv h w, EquivLike.apply_eq_iff_eq, eq_comm]

/-- **The values of `TauCeti.detLineFiberProductEquiv` in the exterior algebra.** For a linear
section `σ` of `(ξ, η) ↦ α ξ - β η`, the isomorphism takes `x ⊗ y` to `q ⊗ t` exactly when
`q ∧ σ t = (-1) ^ (dim Y · dim T) x ∧ y` in the exterior algebra of `X × Y`, where `q`, `x` and
`y` are included along `Q ⊆ X × Y`, `ξ ↦ (ξ, 0)` and `η ↦ (0, η)`. -/
theorem detLineFiberProductEquiv_tmul_eq_tmul_iff {σ : T →ₗ[K] X × Y}
    (hσ : α.coprod (-β) ∘ₗ σ = LinearMap.id) (x : detLine K X) (y : detLine K Y)
    (q : detLine K (LinearMap.ker (α.coprod (-β)))) (t : detLine K T) :
    detLineFiberProductEquiv h (x ⊗ₜ y) = q ⊗ₜ t ↔
      ExteriorAlgebra.map (LinearMap.ker (α.coprod (-β))).subtype (q : ExteriorAlgebra K _) *
          ExteriorAlgebra.map σ (t : ExteriorAlgebra K T) =
        (-1 : K) ^ (finrank K Y * finrank K T) •
          (ExteriorAlgebra.map (LinearMap.inl K X Y) (x : ExteriorAlgebra K X) *
            ExteriorAlgebra.map (LinearMap.inr K X Y) (y : ExteriorAlgebra K Y)) := by
  rw [detLineFiberProductEquiv_eq_iff, Subtype.ext_iff, Submodule.coe_smul,
    coe_detLineShortExactEquiv_tmul_eq_map_mul_map _ _ h hσ, coe_detLineProdEquiv_tmul_eq_mul]

/-! ### Exchanging the factors -/

/-- **Exchanging the factors of a fibre product.** The exchange `X × Y ≃ Y × X` restricts to an
isomorphism of the fibre product of `α` and `β` with that of `β` and `α`, and on determinant lines
it carries `TauCeti.detLineFiberProductEquiv` for `α`, `β` to
`(-1) ^ (dim X · dim Y + dim T · (dim X + dim Y) + dim T)` times that for `β`, `α`, after
exchanging the factors of `det X ⊗ det Y`. -/
theorem rTensor_detLineCongr_detLineFiberProductEquiv (w : detLine K X ⊗[K] detLine K Y) :
    LinearEquiv.rTensor (detLine K T)
        ((LinearEquiv.prodComm K X Y).ofSubmodules _ _
          (LinearMap.map_prodComm_ker_coprod_neg α β)).detLineCongr
        (detLineFiberProductEquiv h w) =
      (-1 : K) ^ (finrank K X * finrank K Y + finrank K T * (finrank K X + finrank K Y) +
          finrank K T) •
        detLineFiberProductEquiv (LinearMap.surjective_coprod_neg_comm α β h)
          (TensorProduct.comm K _ _ w) := by
  set h' := LinearMap.surjective_coprod_neg_comm α β h
  set σ := (LinearEquiv.prodComm K X Y).ofSubmodules _ _
    (LinearMap.map_prodComm_ker_coprod_neg α β)
  -- The exchange of factors intertwines the two short exact sequences, inducing `σ` on the fibre
  -- products and the negation of `T` on the quotients.
  have hnat := detLineCongr_detLineShortExactEquiv (Submodule.injective_subtype _)
    (LinearMap.exact_subtype_ker_map _) h (Submodule.injective_subtype _)
    (LinearMap.exact_subtype_ker_map _) h' σ (LinearEquiv.prodComm K X Y) (LinearEquiv.neg K)
    (by ext <;> simp [σ]) (by rw [LinearMap.coprod_neg_comp_prodComm]; ext <;> simp)
    (detLineFiberProductEquiv h w)
  -- On `det T`, the negation acts by `(-1) ^ dim T`.
  have hneg (z : detLine K (LinearMap.ker (α.coprod (-β))) ⊗[K] detLine K T) :
      TensorProduct.congr σ.detLineCongr (LinearEquiv.neg K).detLineCongr z =
        (-1 : K) ^ finrank K T • LinearEquiv.rTensor (detLine K T) σ.detLineCongr z := by
    induction z using TensorProduct.inductionOn with
    | add z z' hz hz' => rw [map_add, map_add, hz, hz', smul_add]
    | tmul a b =>
      rw [congr_tmul, LinearEquiv.detLineCongr_neg_apply, LinearEquiv.rTensor_tmul, tmul_smul]
  simp only [hneg, map_smul, detLineShortExactEquiv_detLineFiberProductEquiv,
    detLineCongr_prodComm_detLineProdEquiv, smul_smul, ← pow_add] at hnat
  apply (detLineShortExactEquiv (Submodule.injective_subtype _)
    (LinearMap.exact_subtype_ker_map _) h').injective
  simp only [map_smul, detLineShortExactEquiv_detLineFiberProductEquiv, smul_smul, ← pow_add]
  -- Solve `hnat` for the left side; the two signs agree up to an even exponent.
  rw [← smul_right_inj (pow_ne_zero (finrank K T) (neg_ne_zero.2 (one_ne_zero (α := K)))),
    ← hnat, smul_smul, ← pow_add]
  congr 1
  exact neg_one_pow_congr (by simp only [parity_simps]; tauto)

/-! ### Associativity -/

section Assoc

variable {Z S : Type*} [AddCommGroup Z] [Module K Z] [AddCommGroup S] [Module K S]
  [FiniteDimensional K Z] [FiniteDimensional K S] {γ : Y →ₗ[K] S} {δ : Z →ₗ[K] S}

open _root_.LinearMap

/-- The inclusion of the left-bracketed iterated fibre product `(X ×_T Y) ×_S Z` in
`X × (Y × Z)`, through `(X × Y) × Z ≃ X × (Y × Z)`. -/
private abbrev assocInclLeft (α : X →ₗ[K] T) (β : Y →ₗ[K] T) (γ : Y →ₗ[K] S) (δ : Z →ₗ[K] S) :
    ker ((γ ∘ₗ snd K X Y ∘ₗ (ker (α.coprod (-β))).subtype).coprod (-δ)) →ₗ[K] X × (Y × Z) :=
  (LinearEquiv.prodAssoc K X Y Z).toLinearMap ∘ₗ
    (ker (α.coprod (-β))).subtype.prodMap (LinearMap.id : Z →ₗ[K] Z) ∘ₗ
    (ker ((γ ∘ₗ snd K X Y ∘ₗ (ker (α.coprod (-β))).subtype).coprod (-δ))).subtype

/-- The inclusion of the right-bracketed iterated fibre product `X ×_T (Y ×_S Z)` in
`X × (Y × Z)`. -/
private abbrev assocIncl (α : X →ₗ[K] T) (β : Y →ₗ[K] T) (γ : Y →ₗ[K] S) (δ : Z →ₗ[K] S) :
    ker (α.coprod (-(β ∘ₗ fst K Y Z ∘ₗ (ker (γ.coprod (-δ))).subtype))) →ₗ[K] X × (Y × Z) :=
  (LinearMap.id : X →ₗ[K] X).prodMap (ker (γ.coprod (-δ))).subtype ∘ₗ
    (ker (α.coprod (-(β ∘ₗ fst K Y Z ∘ₗ (ker (γ.coprod (-δ))).subtype)))).subtype

/-- The left bracketing of `TauCeti.detLineFiberProductEquiv_assoc`, read in the exterior algebra
of `X × (Y × Z)` through `(X × Y) × Z ≃ X × (Y × Z)`: if `x ⊗ y` goes to `q₁ ⊗ t` and `q₁ ⊗ z` to
`r₁ ⊗ s`, then `r₁ ∧ σ₁₂ s ∧ σ₁ t` is
`(-1) ^ (dim Z · dim S + dim Z · dim T + dim Y · dim T)` times `x ∧ y ∧ z`. -/
private theorem assoc_left (h₁ : Function.Surjective (α.coprod (-β)))
    (h₁₂ : Function.Surjective
      ((γ ∘ₗ snd K X Y ∘ₗ (ker (α.coprod (-β))).subtype).coprod (-δ)))
    {σ₁ : T →ₗ[K] X × Y} (hσ₁ : α.coprod (-β) ∘ₗ σ₁ = LinearMap.id)
    {σ₁₂ : S →ₗ[K] ker (α.coprod (-β)) × Z}
    (hσ₁₂ : (γ ∘ₗ snd K X Y ∘ₗ (ker (α.coprod (-β))).subtype).coprod (-δ) ∘ₗ σ₁₂ =
      LinearMap.id)
    {x : detLine K X} {y : detLine K Y} {z : detLine K Z}
    {q₁ : detLine K (ker (α.coprod (-β)))} {t : detLine K T}
    {r₁ : detLine K (ker ((γ ∘ₗ snd K X Y ∘ₗ (ker (α.coprod (-β))).subtype).coprod (-δ)))}
    {s : detLine K S}
    (e₁ : detLineFiberProductEquiv h₁ (x ⊗ₜ y) = q₁ ⊗ₜ t)
    (e₁₂ : detLineFiberProductEquiv h₁₂ (q₁ ⊗ₜ z) = r₁ ⊗ₜ s) :
    ExteriorAlgebra.map (assocInclLeft α β γ δ) r₁.val *
        ExteriorAlgebra.map ((LinearEquiv.prodAssoc K X Y Z).toLinearMap ∘ₗ
          (ker (α.coprod (-β))).subtype.prodMap (LinearMap.id : Z →ₗ[K] Z) ∘ₗ σ₁₂)
          (s : ExteriorAlgebra K S) *
        ExteriorAlgebra.map ((LinearEquiv.prodAssoc K X Y Z).toLinearMap ∘ₗ
          inl K (X × Y) Z ∘ₗ σ₁) (t : ExteriorAlgebra K T) =
      (-1 : K) ^ (finrank K Z * finrank K S + finrank K Z * finrank K T +
          finrank K Y * finrank K T) •
        (ExteriorAlgebra.map (inl K X (Y × Z)) (x : ExteriorAlgebra K X) *
          ExteriorAlgebra.map (inr K X (Y × Z) ∘ₗ inl K Y Z) (y : ExteriorAlgebra K Y) *
          ExteriorAlgebra.map (inr K X (Y × Z) ∘ₗ inr K Y Z) (z : ExteriorAlgebra K Z)) := by
  set ι := (ker (α.coprod (-β))).subtype.prodMap (LinearMap.id : Z →ₗ[K] Z)
  set A := (LinearEquiv.prodAssoc K X Y Z).toLinearMap
  -- Push the identity of `q₁ ⊗ z ↦ r₁ ⊗ s` to `X × (Y × Z)` along `A ∘ ι`, and that of
  -- `x ⊗ y ↦ q₁ ⊗ t` along the inclusion of `X × Y`.
  have E₁₂ := congrArg (ExteriorAlgebra.map (A ∘ₗ ι))
    ((detLineFiberProductEquiv_tmul_eq_tmul_iff h₁₂ hσ₁₂ q₁ z r₁ s).1 e₁₂)
  have E₁ := congrArg (ExteriorAlgebra.map (A ∘ₗ inl K (X × Y) Z))
    ((detLineFiberProductEquiv_tmul_eq_tmul_iff h₁ hσ₁ x y q₁ t).1 e₁)
  simp only [map_mul, map_smul, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    LinearMap.comp_assoc] at E₁₂ E₁
  have hl : ι ∘ₗ inl K _ Z = inl K (X × Y) Z ∘ₗ (ker (α.coprod (-β))).subtype := by
    ext <;> simp [ι]
  have hr : A ∘ₗ ι ∘ₗ inr K (ker (α.coprod (-β))) Z = inr K X (Y × Z) ∘ₗ inr K Y Z := by
    ext <;> simp [ι, A]
  have hx : A ∘ₗ inl K (X × Y) Z ∘ₗ inl K X Y = inl K X (Y × Z) := by ext <;> simp [A]
  have hy : A ∘ₗ inl K (X × Y) Z ∘ₗ inr K X Y = inr K X (Y × Z) ∘ₗ inl K Y Z := by
    ext <;> simp [A]
  rw [hl, hr] at E₁₂
  rw [hx, hy] at E₁
  -- `r₁ ∧ σ₁₂ s ∧ σ₁ t = ± q₁ ∧ z ∧ σ₁ t = ± q₁ ∧ σ₁ t ∧ z = ± x ∧ y ∧ z`.
  rw [E₁₂, smul_mul_assoc, mul_assoc, ExteriorAlgebra.mul_eq_neg_one_pow_smul_mul_of_mem
      ((inr K X (Y × Z) ∘ₗ inr K Y Z).exteriorAlgebra_map_mem_exteriorPower z.property)
      ((A ∘ₗ inl K (X × Y) Z ∘ₗ σ₁).exteriorAlgebra_map_mem_exteriorPower t.property),
    mul_smul_comm, ← mul_assoc, E₁]
  simp only [smul_mul_assoc, smul_smul, ← pow_add]
  congr 1; ring

/-- The right bracketing of `TauCeti.detLineFiberProductEquiv_assoc` in the exterior algebra of
`X × (Y × Z)`: if `y ⊗ z` goes to `q₂ ⊗ s'` and `x ⊗ q₂` to `r₂ ⊗ t'`, then
`r₂ ∧ σ₂ s' ∧ σ₂₂ t'` is `(-1) ^ (dim S · dim T + dim Q₂ · dim T + dim Z · dim S)` times
`x ∧ y ∧ z`. -/
private theorem assoc_right
    (h₂ : Function.Surjective (γ.coprod (-δ)))
    (h₂₂ : Function.Surjective (α.coprod (-(β ∘ₗ fst K Y Z ∘ₗ (ker (γ.coprod (-δ))).subtype))))
    {σ₂ : S →ₗ[K] Y × Z} (hσ₂ : γ.coprod (-δ) ∘ₗ σ₂ = LinearMap.id)
    {σ₂₂ : T →ₗ[K] X × ker (γ.coprod (-δ))}
    (hσ₂₂ : α.coprod (-(β ∘ₗ fst K Y Z ∘ₗ (ker (γ.coprod (-δ))).subtype)) ∘ₗ σ₂₂ =
      LinearMap.id)
    {x : detLine K X} {y : detLine K Y} {z : detLine K Z}
    {q₂ : detLine K (ker (γ.coprod (-δ)))} {s' : detLine K S}
    {r₂ : detLine K (ker (α.coprod (-(β ∘ₗ fst K Y Z ∘ₗ (ker (γ.coprod (-δ))).subtype))))}
    {t' : detLine K T}
    (e₂ : detLineFiberProductEquiv h₂ (y ⊗ₜ z) = q₂ ⊗ₜ s')
    (e₂₂ : detLineFiberProductEquiv h₂₂ (x ⊗ₜ q₂) = r₂ ⊗ₜ t') :
    ExteriorAlgebra.map (assocIncl α β γ δ) r₂.val *
        ExteriorAlgebra.map (inr K X (Y × Z) ∘ₗ σ₂) (s' : ExteriorAlgebra K S) *
        ExteriorAlgebra.map ((LinearMap.id : X →ₗ[K] X).prodMap (ker (γ.coprod (-δ))).subtype ∘ₗ
          σ₂₂) (t' : ExteriorAlgebra K T) =
      (-1 : K) ^ (finrank K S * finrank K T + finrank K (ker (γ.coprod (-δ))) * finrank K T +
          finrank K Z * finrank K S) •
        (ExteriorAlgebra.map (inl K X (Y × Z)) (x : ExteriorAlgebra K X) *
          ExteriorAlgebra.map (inr K X (Y × Z) ∘ₗ inl K Y Z) (y : ExteriorAlgebra K Y) *
          ExteriorAlgebra.map (inr K X (Y × Z) ∘ₗ inr K Y Z) (z : ExteriorAlgebra K Z)) := by
  set ι := (LinearMap.id : X →ₗ[K] X).prodMap (ker (γ.coprod (-δ))).subtype
  -- Push the identity of `x ⊗ q₂ ↦ r₂ ⊗ t'` to `X × (Y × Z)` along `ι`, and that of
  -- `y ⊗ z ↦ q₂ ⊗ s'` along the inclusion of `Y × Z`.
  have E₂₂ := congrArg (ExteriorAlgebra.map ι)
    ((detLineFiberProductEquiv_tmul_eq_tmul_iff h₂₂ hσ₂₂ x q₂ r₂ t').1 e₂₂)
  have E₂ := congrArg (ExteriorAlgebra.map (inr K X (Y × Z)))
    ((detLineFiberProductEquiv_tmul_eq_tmul_iff h₂ hσ₂ y z q₂ s').1 e₂)
  simp only [map_mul, map_smul, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map] at E₂₂ E₂
  have hl : ι ∘ₗ inl K X (ker (γ.coprod (-δ))) = inl K X (Y × Z) := by
    ext <;> simp [ι]
  have hr : ι ∘ₗ inr K X (ker (γ.coprod (-δ))) =
      inr K X (Y × Z) ∘ₗ (ker (γ.coprod (-δ))).subtype := by
    ext <;> simp [ι]
  rw [hl, hr] at E₂₂
  -- `r₂ ∧ σ₂ s' ∧ σ₂₂ t' = ± r₂ ∧ σ₂₂ t' ∧ σ₂ s' = ± x ∧ q₂ ∧ σ₂ s' = ± x ∧ y ∧ z`.
  rw [mul_assoc, ExteriorAlgebra.mul_eq_neg_one_pow_smul_mul_of_mem
      ((inr K X (Y × Z) ∘ₗ σ₂).exteriorAlgebra_map_mem_exteriorPower s'.property)
      ((ι ∘ₗ σ₂₂).exteriorAlgebra_map_mem_exteriorPower t'.property),
    mul_smul_comm, ← mul_assoc, E₂₂, smul_mul_assoc, mul_assoc, E₂]
  simp only [mul_smul_comm, smul_smul, ← pow_add, ← mul_assoc]
  congr 1; ring

/-- The map `(ξ, (η, ζ)) ↦ (γ η - δ ζ, α ξ - β η)` cutting the iterated fibre product
`X ×_T (Y ×_S Z)` out of `X × (Y × Z)`. -/
private abbrev assocCut (α : X →ₗ[K] T) (β : Y →ₗ[K] T) (γ : Y →ₗ[K] S) (δ : Z →ₗ[K] S) :
    X × (Y × Z) →ₗ[K] S × T :=
  (γ.coprod (-δ) ∘ₗ snd K X (Y × Z)).prod (α.coprod (-β) ∘ₗ
    (LinearMap.id : X →ₗ[K] X).prodMap (fst K Y Z))

omit [FiniteDimensional K X] [FiniteDimensional K Y] [FiniteDimensional K T]
  [FiniteDimensional K Z] [FiniteDimensional K S] in
/-- The iterated fibre product `X ×_T (Y ×_S Z)`, included in `X × (Y × Z)`, is the kernel of
`(ξ, (η, ζ)) ↦ (γ η - δ ζ, α ξ - β η)`. -/
private theorem exact_assocCut :
    Function.Exact (assocIncl α β γ δ) (assocCut α β γ δ) := by
  rintro ⟨ξ, η, ζ⟩
  simp [assocCut, and_comm]

omit [FiniteDimensional K X] [FiniteDimensional K Y] [FiniteDimensional K T]
  [FiniteDimensional K Z] [FiniteDimensional K S] in
/-- Read through the left bracketing, lifts of `S` along a section of the cut of
`(X ×_T Y) ×_S Z` and of `T` along a section of the cut of `X ×_T Y` lift the shear
`(s, t) ↦ (s + γ η, t)` along `(ξ, (η, ζ)) ↦ (γ η - δ ζ, α ξ - β η)`, where `(ξ, η)` is the lift of
`t`. -/
private theorem assocCut_comp_coprod_left {σ₁ : T →ₗ[K] X × Y}
    (hσ₁ : α.coprod (-β) ∘ₗ σ₁ = LinearMap.id) {σ₁₂ : S →ₗ[K] ker (α.coprod (-β)) × Z}
    (hσ₁₂ : (γ ∘ₗ snd K X Y ∘ₗ (ker (α.coprod (-β))).subtype).coprod (-δ) ∘ₗ σ₁₂ =
      LinearMap.id) :
    assocCut α β γ δ ∘ₗ ((LinearEquiv.prodAssoc K X Y Z).toLinearMap ∘ₗ
      ((ker (α.coprod (-β))).subtype.prodMap (LinearMap.id : Z →ₗ[K] Z) ∘ₗ σ₁₂)).coprod
        ((LinearEquiv.prodAssoc K X Y Z).toLinearMap ∘ₗ inl K (X × Y) Z ∘ₗ σ₁) =
      (γ ∘ₗ snd K X Y ∘ₗ σ₁).shear.toLinearMap := by
  have h₁₂ (s : S) : γ (↑(σ₁₂ s).1 : X × Y).2 + -δ (σ₁₂ s).2 = s := by
    simpa using LinearMap.congr_fun hσ₁₂ s
  have h₁ (t : T) : α (σ₁ t).1 + -β (σ₁ t).2 = t := by
    simpa using LinearMap.congr_fun hσ₁ t
  have hk (s : S) : α (↑(σ₁₂ s).1 : X × Y).1 + -β (↑(σ₁₂ s).1 : X × Y).2 = 0 := by
    have h := LinearMap.mem_ker.mp (σ₁₂ s).1.property
    rwa [LinearMap.coprod_apply, LinearMap.neg_apply] at h
  ext s <;> simp [h₁₂, h₁, hk]

omit [FiniteDimensional K X] [FiniteDimensional K Y] [FiniteDimensional K T]
  [FiniteDimensional K Z] [FiniteDimensional K S] in
/-- Read through the right bracketing, lifts of `S` along a section of the cut of `Y ×_S Z` and
of `T` along a section of the cut of `X ×_T (Y ×_S Z)` lift the block triangular map
`(s, t) ↦ (s, t - β η)` along `(ξ, (η, ζ)) ↦ (γ η - δ ζ, α ξ - β η)`, where `(η, ζ)` is the lift
of `s`. -/
private theorem assocCut_comp_coprod_right {σ₂ : S →ₗ[K] Y × Z}
    (hσ₂ : γ.coprod (-δ) ∘ₗ σ₂ = LinearMap.id) {σ₂₂ : T →ₗ[K] X × ker (γ.coprod (-δ))}
    (hσ₂₂ : α.coprod (-(β ∘ₗ fst K Y Z ∘ₗ (ker (γ.coprod (-δ))).subtype)) ∘ₗ σ₂₂ =
      LinearMap.id) :
    assocCut α β γ δ ∘ₗ (inr K X (Y × Z) ∘ₗ σ₂).coprod
        ((LinearMap.id : X →ₗ[K] X).prodMap (ker (γ.coprod (-δ))).subtype ∘ₗ σ₂₂) =
      ((LinearEquiv.refl K S).skewProd (LinearEquiv.refl K T)
        (-(β ∘ₗ fst K Y Z ∘ₗ σ₂))).toLinearMap := by
  have h₂ (s : S) : γ (σ₂ s).1 + -δ (σ₂ s).2 = s := by
    simpa using LinearMap.congr_fun hσ₂ s
  have h₂₂ (t : T) : α (σ₂₂ t).1 + -β (↑(σ₂₂ t).2 : Y × Z).1 = t := by
    simpa using LinearMap.congr_fun hσ₂₂ t
  ext s <;> simp [LinearEquiv.skewProd_apply, h₂, h₂₂]

omit [FiniteDimensional K X] [FiniteDimensional K Y] [FiniteDimensional K T]
  [FiniteDimensional K Z] [FiniteDimensional K S] in
/-- The inclusion of the iterated fibre product `X ×_T (Y ×_S Z)` in `X × (Y × Z)` is
injective. -/
private theorem injective_assocIncl : Function.Injective (assocIncl α β γ δ) :=
  (injective_prodMap (f := (LinearMap.id : X →ₗ[K] X)) Function.injective_id
    (Submodule.injective_subtype _)).comp (Submodule.injective_subtype _)

omit [FiniteDimensional K X] [FiniteDimensional K Y] [FiniteDimensional K T]
  [FiniteDimensional K Z] [FiniteDimensional K S] in
/-- Through the reassociation `(X ×_T Y) ×_S Z ≃ X ×_T (Y ×_S Z)`, the inclusions of the two
iterated fibre products in `X × (Y × Z)` agree. -/
private theorem assocIncl_comp_fiberProductAssoc :
    assocIncl α β γ δ ∘ₗ (fiberProductAssoc α β γ δ).toLinearMap = assocInclLeft α β γ δ :=
  LinearMap.ext fun r ↦ prodMap_subtype_fiberProductAssoc_apply r

/-- **Associativity of fibre products on determinant lines.** For `α : X → T`, `β : Y → T`,
`γ : Y → S` and `δ : Z → S`, suppose that `x ⊗ y ⊗ z` is carried through the left bracketing,
`x ⊗ y ↦ q₁ ⊗ t` and `q₁ ⊗ z ↦ r₁ ⊗ s`, and through the right bracketing, `y ⊗ z ↦ q₂ ⊗ s'` and
`x ⊗ q₂ ↦ r₂ ⊗ t'`, by `TauCeti.detLineFiberProductEquiv`. Then the reassociation
`(X ×_T Y) ×_S Z ≃ X ×_T (Y ×_S Z)` (`LinearMap.fiberProductAssoc`) carries `r₁ ⊗ s ⊗ t` to
`r₂ ⊗ s' ⊗ t'`, with no sign: in the formal notation `[X][T]^∨[Y]`, both are
`[X][T]^∨[Y][S]^∨[Z]`. Only transversality of the left bracketing is assumed; that of the right
bracketing follows (`LinearMap.surjective_coprod_of_comp_left`,
`LinearMap.surjective_coprod_neg_assoc_outer`). -/
theorem detLineFiberProductEquiv_assoc (h₁ : Function.Surjective (α.coprod (-β)))
    (h₁₂ : Function.Surjective
      ((γ ∘ₗ snd K X Y ∘ₗ (ker (α.coprod (-β))).subtype).coprod (-δ)))
    {x : detLine K X} {y : detLine K Y} {z : detLine K Z}
    {q₁ : detLine K (ker (α.coprod (-β)))} {q₂ : detLine K (ker (γ.coprod (-δ)))}
    {r₁ : detLine K (ker ((γ ∘ₗ snd K X Y ∘ₗ (ker (α.coprod (-β))).subtype).coprod (-δ)))}
    {r₂ : detLine K (ker (α.coprod (-(β ∘ₗ fst K Y Z ∘ₗ (ker (γ.coprod (-δ))).subtype))))}
    {s s' : detLine K S} {t t' : detLine K T}
    (e₁ : detLineFiberProductEquiv h₁ (x ⊗ₜ y) = q₁ ⊗ₜ t)
    (e₁₂ : detLineFiberProductEquiv h₁₂ (q₁ ⊗ₜ z) = r₁ ⊗ₜ s)
    (e₂ : detLineFiberProductEquiv (α := γ) (β := δ) (surjective_coprod_of_comp_left h₁₂)
      (y ⊗ₜ z) = q₂ ⊗ₜ s')
    (e₂₂ : detLineFiberProductEquiv (β := β ∘ₗ fst K Y Z ∘ₗ (ker (γ.coprod (-δ))).subtype)
      (surjective_coprod_neg_assoc_outer h₁ h₁₂) (x ⊗ₜ q₂) = r₂ ⊗ₜ t') :
    (fiberProductAssoc α β γ δ).detLineCongr r₁ ⊗ₜ[K] (s ⊗ₜ[K] t) =
      r₂ ⊗ₜ[K] (s' ⊗ₜ[K] t') := by
  have h₂ : Function.Surjective (γ.coprod (-δ)) := surjective_coprod_of_comp_left h₁₂
  have h₂₂ : Function.Surjective
      (α.coprod (-(β ∘ₗ fst K Y Z ∘ₗ (ker (γ.coprod (-δ))).subtype))) :=
    surjective_coprod_neg_assoc_outer h₁ h₁₂
  obtain ⟨σ₁, hσ₁⟩ := exists_rightInverse_of_surjective _ (range_eq_top.2 h₁)
  obtain ⟨σ₁₂, hσ₁₂⟩ := exists_rightInverse_of_surjective _ (range_eq_top.2 h₁₂)
  obtain ⟨σ₂, hσ₂⟩ := exists_rightInverse_of_surjective _ (range_eq_top.2 h₂)
  obtain ⟨σ₂₂, hσ₂₂⟩ := exists_rightInverse_of_surjective _ (range_eq_top.2 h₂₂)
  have hR := assocCut_comp_coprod_right hσ₂ hσ₂₂
  have hG : Function.Surjective (assocCut α β γ δ) := fun w ↦ ⟨_,
    (LinearMap.congr_fun hR (((LinearEquiv.refl K S).skewProd (LinearEquiv.refl K T)
      (-(β ∘ₗ fst K Y Z ∘ₗ σ₂))).symm w)).trans (LinearEquiv.apply_symm_apply _ w)⟩
  have hj := injective_assocIncl (α := α) (β := β) (γ := γ) (δ := δ)
  -- Read both bracketings in `X × (Y × Z)` through the cut of `X ×_T (Y ×_S Z)`, using the lifts
  -- of `S × T` given by the two sides; both give `± x ∧ y ∧ z`, with the same sign.
  have L := map_mul_map_eq_det_smul_coe_detLineShortExactEquiv hj exact_assocCut hG _
    (assocCut_comp_coprod_left hσ₁ hσ₁₂)
    ((fiberProductAssoc α β γ δ).detLineCongr r₁ :
      detLine K (ker (α.coprod (-(β ∘ₗ fst K Y Z ∘ₗ (ker (γ.coprod (-δ))).subtype)))))
    (detLineProdEquiv K S T (s ⊗ₜ t))
  have R := map_mul_map_eq_det_smul_coe_detLineShortExactEquiv hj exact_assocCut hG _ hR r₂
    (detLineProdEquiv K S T (s' ⊗ₜ t'))
  rw [LinearMap.det_coe_shear, one_smul] at L
  rw [← LinearEquiv.coe_det, LinearEquiv.det_skewProd] at R
  simp only [LinearEquiv.det_refl, mul_one, Units.val_one, one_smul] at R
  have HL := assoc_left h₁ h₁₂ hσ₁ hσ₁₂ e₁ e₁₂
  have HR := assoc_right h₂ h₂₂ hσ₂ hσ₂₂ e₂ e₂₂
  rw [LinearEquiv.coe_detLineCongr, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    assocIncl_comp_fiberProductAssoc] at L
  simp only [coe_detLineProdEquiv_tmul_eq_mul, map_mul, ← AlgHom.comp_apply,
    ExteriorAlgebra.map_comp_map, coprod_inl, coprod_inr] at L R
  -- The two signs agree since `dim Q₂ + dim S = dim Y + dim Z`.
  have hQ₂ := finrank_ker_coprod_neg_add h₂
  have hexp : finrank K S * finrank K T + finrank K (ker (γ.coprod (-δ))) * finrank K T +
      finrank K Z * finrank K S =
        finrank K Z * finrank K S + finrank K Z * finrank K T + finrank K Y * finrank K T := by
    rw [← add_mul, add_comm (finrank K S), hQ₂]; ring
  rw [← mul_assoc, HL] at L
  rw [← mul_assoc, HR, hexp] at R
  have key := L.symm.trans R
  rw [Subtype.coe_inj, EquivLike.apply_eq_iff_eq] at key
  apply (LinearEquiv.lTensor _ (detLineProdEquiv K S T)).injective
  simpa only [LinearEquiv.lTensor_tmul] using key

end Assoc

/-! ### Boundaries -/

section Boundary

open _root_.LinearMap

variable {X' Y' : Type*} [AddCommGroup X'] [Module K X'] [AddCommGroup Y'] [Module K Y']
  [FiniteDimensional K X'] [FiniteDimensional K Y'] {α' : X' →ₗ[K] T} {β' : Y' →ₗ[K] T}

/-- Both boundary formulas, read in the exterior algebra of `X × Y`. Let `j : X' × Y' → X × Y` be
a map over the identity of `T` carrying the fibre product `Q' = X' ×_T Y'` by `i` onto a hyperplane
of `Q = X ×_T Y`, and let `v ∈ Q` lie outside it. Then the subspace-first isomorphism of
`0 → Q → X × Y → T → 0` takes the outward-first image along `v` of the fibre-product image of `w`
to `(-1) ^ (dim Y' · dim T)` times `v ∧ j w`. -/
private theorem coe_detLineShortExactEquiv_rTensor_detLineFiberProductEquiv
    (hQ : Function.Surjective (α.coprod (-β))) (hQ' : Function.Surjective (α'.coprod (-β')))
    {i : ker (α'.coprod (-β')) →ₗ[K] ker (α.coprod (-β))} {j : X' × Y' →ₗ[K] X × Y}
    (hi : Function.Injective i) {v : ker (α.coprod (-β))} (hv : v ∉ range i)
    (hdim : finrank K (ker (α'.coprod (-β'))) + 1 = finrank K (ker (α.coprod (-β))))
    (hgi : (ker (α.coprod (-β))).subtype ∘ₗ i = j ∘ₗ (ker (α'.coprod (-β'))).subtype)
    (hhj : α.coprod (-β) ∘ₗ j = α'.coprod (-β')) (w : detLine K X' ⊗[K] detLine K Y') :
    (detLineShortExactEquiv (Submodule.injective_subtype _) (exact_subtype_ker_map _) hQ
        (LinearEquiv.rTensor (detLine K T) (detLineTransverseEquiv hi hv hdim)
          (detLineFiberProductEquiv hQ' w)) : ExteriorAlgebra K (X × Y)) =
      (-1 : K) ^ (finrank K Y' * finrank K T) •
        (ExteriorAlgebra.ι K (v : X × Y) *
          ExteriorAlgebra.map j (detLineProdEquiv K X' Y' w : ExteriorAlgebra K (X' × Y'))) := by
  rw [coe_detLineShortExactEquiv_rTensor_detLineTransverseEquiv (Submodule.injective_subtype _)
      (exact_subtype_ker_map _) hQ (Submodule.injective_subtype _) (exact_subtype_ker_map _) hQ'
      hi hv hdim hgi hhj,
    detLineShortExactEquiv_detLineFiberProductEquiv, Submodule.coe_smul, map_smul, mul_smul_comm,
    Submodule.subtype_apply]

/-- In the exterior algebra of `X × Y`, a vector `(ξ, η)` times the image of `x ⊗ y` in
`det (X × Y)`, for `x` the image of an element of `det p` along a subspace `p` of `X`, is `ξ ∧ x`
times `y`: the component `η` is killed by `y`, which has top degree. -/
private theorem ι_mul_map_detLineProdEquiv_left {p : Submodule K X} (ξ : X × Y)
    (w : detLine K p ⊗[K] detLine K Y) :
    ExteriorAlgebra.ι K ξ * ExteriorAlgebra.map (p.subtype.prodMap (LinearMap.id : Y →ₗ[K] Y))
        (detLineProdEquiv K p Y w : ExteriorAlgebra K (p × Y)) =
      ExteriorAlgebra.map (inl K X Y) (ExteriorAlgebra.ι K ξ.1) *
        ExteriorAlgebra.map (p.subtype.prodMap (LinearMap.id : Y →ₗ[K] Y))
          (detLineProdEquiv K p Y w : ExteriorAlgebra K (p × Y)) := by
  induction w using TensorProduct.inductionOn with
  | add w w' hw hw' => simp only [map_add, Submodule.coe_add, mul_add, hw, hw']
  | tmul x y =>
    rw [map_prodMap_coe_detLineProdEquiv_tmul, ExteriorAlgebra.map_id, AlgHom.id_apply,
      ExteriorAlgebra.ι_prod_eq_map_inl_add_map_inr, add_mul, add_eq_left]
    -- The component `ξ.2` moves past `x`, up to a sign,
    have hcomm := ExteriorAlgebra.mul_eq_neg_one_pow_smul_mul_of_mem
      ((inr K X Y).exteriorAlgebra_map_mem_exteriorPower
        (ExteriorAlgebra.ι_mem_exteriorPower_one ξ.2))
      ((inl K X Y).exteriorAlgebra_map_mem_exteriorPower
        (p.subtype.exteriorAlgebra_map_mem_exteriorPower x.property))
    -- and is then killed by `y`, which has top degree in `Y`.
    rw [← mul_assoc, hcomm, smul_mul_assoc, mul_assoc, map_ι_mul_map_coe_detLine_eq_zero, mul_zero,
      smul_zero]

/-- **The boundary of a fibre product along the first factor.** Let `p` be a hyperplane in `X`,
with `α ∘ p.subtype` transverse to `β`, and let `v` be a vector of the fibre product
`Q = X ×_T Y` with `v.1 ∉ p`, so that `p ×_T Y` is a hyperplane in `Q` not containing `v`. Then
the outward-first isomorphisms `TauCeti.detLineTransverseEquiv` of `p ×_T Y` in `Q` along `v`
and of `p` in `X` along `v.1` intertwine the fibre product isomorphisms
`TauCeti.detLineFiberProductEquiv` of `p ×_T Y` and of `Q`, with no sign. This is the first term
of the boundary formula `∂(X ×_T Y) = (∂X) ×_T Y + (-1) ^ (dim X + dim T) X ×_T ∂Y`. -/
theorem rTensor_detLineTransverseEquiv_detLineFiberProductEquiv_left {p : Submodule K X}
    (h : Function.Surjective ((α ∘ₗ p.subtype).coprod (-β))) {v : ker (α.coprod (-β))}
    (hv₁ : (v : X × Y).1 ∉ p) (hp : finrank K p + 1 = finrank K X)
    (w : detLine K p ⊗[K] detLine K Y) :
    LinearEquiv.rTensor (detLine K T)
        (detLineTransverseEquiv (fiberProductInclusionLeft_injective (α := α) (β := β) p)
          (mt mem_range_fiberProductInclusionLeft.1 hv₁)
          (finrank_ker_comp_subtype_coprod_neg_add_one h hp))
        (detLineFiberProductEquiv h w) =
      detLineFiberProductEquiv (surjective_coprod_of_comp_left h)
        (LinearEquiv.rTensor (detLine K Y)
          (detLineTransverseEquiv (v := (v : X × Y).1) p.injective_subtype
            (by rwa [Submodule.range_subtype]) hp)
          w) := by
  have hgi : (ker (α.coprod (-β))).subtype ∘ₗ fiberProductInclusionLeft α β p =
      p.subtype.prodMap (LinearMap.id : Y →ₗ[K] Y) ∘ₗ
        (ker ((α ∘ₗ p.subtype).coprod (-β))).subtype := by
    ext <;> simp
  have hhj : α.coprod (-β) ∘ₗ p.subtype.prodMap (LinearMap.id : Y →ₗ[K] Y) =
      (α ∘ₗ p.subtype).coprod (-β) := by
    ext <;> simp
  refine ((detLineFiberProductEquiv_eq_iff _ _ _).2 (Subtype.ext ?_)).symm
  -- Read both sides in the exterior algebra of `X × Y`, through the inclusion `p × Y → X × Y`.
  rw [coe_detLineShortExactEquiv_rTensor_detLineFiberProductEquiv
      (surjective_coprod_of_comp_left h) h (fiberProductInclusionLeft_injective (α := α) (β := β) p)
      (mt mem_range_fiberProductInclusionLeft.1 hv₁)
      (finrank_ker_comp_subtype_coprod_neg_add_one h hp) hgi hhj, Submodule.coe_smul]
  -- The component of `v` in `Y` drops out; both sides carry the same sign.
  rw [ι_mul_map_detLineProdEquiv_left]
  congr 1
  induction w using TensorProduct.inductionOn with
  | add w w' hw hw' => simp only [map_add, Submodule.coe_add, mul_add, hw, hw']
  | tmul x y =>
    rw [LinearEquiv.rTensor_tmul, map_prodMap_coe_detLineProdEquiv_tmul,
      coe_detLineProdEquiv_tmul_eq_mul, coe_detLineTransverseEquiv, map_mul,
      ExteriorAlgebra.map_id, AlgHom.id_apply, mul_assoc]

/-- In the exterior algebra of `X × Y`, a vector `(ξ, η)` times the image of `x ⊗ y` in
`det (X × Y)`, for `y` the image of an element of `det p` along a subspace `p` of `Y`, is
`(-1) ^ dim X` times `x` times `η ∧ y`: the component `ξ` is killed by `x`, which has top degree,
and `η` moves past `x`. -/
private theorem ι_mul_map_detLineProdEquiv_right {p : Submodule K Y} {ξ : X × Y}
    (hξ : ξ.2 ∉ LinearMap.range p.subtype) (hp : finrank K p + 1 = finrank K Y)
    (w : detLine K X ⊗[K] detLine K p) :
    ExteriorAlgebra.ι K ξ * ExteriorAlgebra.map ((LinearMap.id : X →ₗ[K] X).prodMap p.subtype)
        (detLineProdEquiv K X p w : ExteriorAlgebra K (X × p)) =
      (-1 : K) ^ finrank K X • (detLineProdEquiv K X Y
        (LinearEquiv.lTensor (detLine K X) (detLineTransverseEquiv p.injective_subtype hξ hp) w) :
          ExteriorAlgebra K (X × Y)) := by
  induction w using TensorProduct.inductionOn with
  | add w w' hw hw' => simp only [map_add, Submodule.coe_add, mul_add, hw, hw', smul_add]
  | tmul x y =>
    rw [map_prodMap_coe_detLineProdEquiv_tmul, LinearEquiv.lTensor_tmul,
      coe_detLineProdEquiv_tmul_eq_mul, coe_detLineTransverseEquiv, map_mul,
      ExteriorAlgebra.map_id, AlgHom.id_apply, ExteriorAlgebra.ι_prod_eq_map_inl_add_map_inr,
      add_mul, ← mul_assoc]
    -- The component `ξ.2` moves past `x` at the sign `(-1) ^ dim X`.
    have hcomm := ExteriorAlgebra.mul_eq_neg_one_pow_smul_mul_of_mem
      ((inr K X Y).exteriorAlgebra_map_mem_exteriorPower
        (ExteriorAlgebra.ι_mem_exteriorPower_one ξ.2))
      ((inl K X Y).exteriorAlgebra_map_mem_exteriorPower x.property)
    -- The component `ξ.1` is killed by `x`, which has top degree in `X`.
    rw [map_ι_mul_map_coe_detLine_eq_zero, zero_mul, zero_add, ← mul_assoc, hcomm, smul_mul_assoc,
      mul_one, mul_assoc]

/-- **The boundary of a fibre product along the second factor.** Let `p` be a hyperplane in `Y`,
with `α` transverse to `β ∘ p.subtype`, and let `v` be a vector of the fibre product
`Q = X ×_T Y` with `v.2 ∉ p`, so that `X ×_T p` is a hyperplane in `Q` not containing `v`. Then
the outward-first isomorphisms `TauCeti.detLineTransverseEquiv` of `X ×_T p` in `Q` along `v`
and of `p` in `Y` along `v.2` intertwine the fibre product isomorphisms
`TauCeti.detLineFiberProductEquiv` of `X ×_T p` and of `Q` up to the sign
`(-1) ^ (dim X + dim T)`. This is the second term of the boundary formula
`∂(X ×_T Y) = (∂X) ×_T Y + (-1) ^ (dim X + dim T) X ×_T ∂Y`. -/
theorem rTensor_detLineTransverseEquiv_detLineFiberProductEquiv_right {p : Submodule K Y}
    (h : Function.Surjective (α.coprod (-(β ∘ₗ p.subtype)))) {v : ker (α.coprod (-β))}
    (hv₂ : (v : X × Y).2 ∉ p) (hp : finrank K p + 1 = finrank K Y)
    (w : detLine K X ⊗[K] detLine K p) :
    LinearEquiv.rTensor (detLine K T)
        (detLineTransverseEquiv (fiberProductInclusionRight_injective (α := α) (β := β) p)
          (mt mem_range_fiberProductInclusionRight.1 hv₂)
          (finrank_ker_coprod_neg_comp_subtype_add_one h hp))
        (detLineFiberProductEquiv h w) =
      (-1 : K) ^ (finrank K X + finrank K T) •
        detLineFiberProductEquiv (surjective_coprod_neg_of_comp_right h)
          (LinearEquiv.lTensor (detLine K X)
            (detLineTransverseEquiv (v := (v : X × Y).2) p.injective_subtype
              (by rwa [Submodule.range_subtype]) hp)
            w) := by
  have hgi : (ker (α.coprod (-β))).subtype ∘ₗ fiberProductInclusionRight α β p =
      (LinearMap.id : X →ₗ[K] X).prodMap p.subtype ∘ₗ
        (ker (α.coprod (-(β ∘ₗ p.subtype)))).subtype := by
    ext <;> simp
  have hhj : α.coprod (-β) ∘ₗ (LinearMap.id : X →ₗ[K] X).prodMap p.subtype =
      α.coprod (-(β ∘ₗ p.subtype)) := by
    ext <;> simp
  rw [← map_smul]
  refine ((detLineFiberProductEquiv_eq_iff _ _ _).2 (Subtype.ext ?_)).symm
  -- Read both sides in the exterior algebra of `X × Y`, through the inclusion `X × p → X × Y`.
  rw [coe_detLineShortExactEquiv_rTensor_detLineFiberProductEquiv
      (surjective_coprod_neg_of_comp_right h) h
      (fiberProductInclusionRight_injective (α := α) (β := β) p)
      (mt mem_range_fiberProductInclusionRight.1 hv₂)
      (finrank_ker_coprod_neg_comp_subtype_add_one h hp) hgi hhj, Submodule.coe_smul]
  -- Move the outward vector past `det X`, at the sign `(-1) ^ dim X`, and collect the signs.
  rw [ι_mul_map_detLineProdEquiv_right (ξ := (v : X × Y)) (by rwa [Submodule.range_subtype]) hp,
    map_smul, Submodule.coe_smul, smul_smul, smul_smul, ← pow_add, ← pow_add]
  -- The signs agree since `dim Y = dim p + 1`.
  congr 1
  rw [show finrank K Y * finrank K T + (finrank K X + finrank K T) =
      finrank K p * finrank K T + finrank K X + 2 * finrank K T by rw [← hp]; ring,
    pow_add _ _ (2 * _), (even_two_mul _).neg_one_pow, mul_one]

end Boundary

end TauCeti
