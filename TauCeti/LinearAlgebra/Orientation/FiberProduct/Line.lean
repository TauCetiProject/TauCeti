/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Orientation.FiberProduct.Basic
public import TauCeti.LinearAlgebra.Orientation.Line

/-!
# Coefficient transports of orientation lines along transverse fibre products

Let `α : X → T` and `β : Y → T` be transverse linear maps of finite-dimensional vector spaces over
a linearly ordered field, with fibre product `Q = X ×_T Y`. Orientations of `X`, `Y` and `T` orient
`Q` by the convention `[X][Y] = (-1) ^ (dim Y · dim T) [Q][T]` (`Orientation.fiberProduct`), which
reads as the formal product `[Q] = [X][T]^∨[Y]`. When the orientations are not chosen, as for the
negative bundles of the critical submanifolds of a Morse–Bott function, which need not be
orientable, the same convention is a map of *orientation lines*, the rank-one coefficient modules
`o(V)` of the functions on the orientations of `V` changing sign with the orientation
(`TauCeti.orientationLine`). This file constructs this map and transports the laws of fibre product
orientations to it.

**The transport.** For a commutative ring `R`, the trilinear map
(`TauCeti.orientationLineFiberProduct`)

`o(X) × o(T) × o(Y) → o(Q)`

sends `(g, k, l)` to the function whose value at the fibre product orientation of `ox`, `oy` and
`ot` is `g ox * k ot * l oy` (`TauCeti.orientationLineFiberProduct_apply_fiberProduct`). It is well
defined because reversing any of the three orientations reverses both sides. The factors are in
the trajectory-first order `[X][T]^∨[Y]`; the base enters through `o(T)` rather than its dual,
through the identification `o(T)^∨ ≅ o(T)` given by the pairing `(k, k') ↦ k ot * k' ot`, which
does not depend on `ot`. A generator of each line, the value `1` at an orientation, goes to a
generator, the value `1` at the fibre product orientation, so this is the coefficient form of the
convention.

**The laws.** Transporting orientation lines along the linear isomorphisms of fibre products
(`LinearEquiv.orientationLineCongr`) and along boundary orientations
(`TauCeti.orientationLineCongrOfMap` for `Orientation.transverse`), the laws of
`TauCeti.LinearAlgebra.Orientation.FiberProduct.Basic` become identities of coefficient
transports:

* exchanging the factors costs `(-1) ^ (dim X · dim Y + dim T · (dim X + dim Y) + dim T)`
  (`TauCeti.orientationLineCongr_orientationLineFiberProduct_comm`);
* iterated fibre products are associative with no sign
  (`TauCeti.orientationLineCongr_orientationLineFiberProduct_assoc`);
* the boundary formula `∂(X ×_T Y) = (∂X) ×_T Y + (-1) ^ (dim X + dim T) X ×_T ∂Y` holds for the
  transports along outward-first boundary orientations
  (`TauCeti.orientationLineCongrOfMap_transverse_orientationLineFiberProduct_left` and
  `TauCeti.orientationLineCongrOfMap_transverse_orientationLineFiberProduct_right`).

This is the linear input for the pullback and pushforward coefficient transports through which
the signed trajectory correspondences of a Morse–Bott complex act on chains with coefficients in
the orientation lines of the negative bundles: a broken stratum `𝓜(C, E) ×_E 𝓜(E, D)` is a fibre
product over the critical submanifold `E`, and the faces of compactified trajectory spaces are
oriented by the boundary formula.

## Main definitions

* `TauCeti.orientationLineFiberProduct`: the coefficient transport `o(X) × o(T) × o(Y) → o(Q)` of
  a transverse fibre product.

## Main results

* `TauCeti.orientationLineFiberProduct_apply_fiberProduct`: its value at a fibre product
  orientation.
* `TauCeti.orientationLineFiberProduct_eq_orientationLineEquiv_symm_one`: it sends generators to a
  generator.
* `TauCeti.orientationLineCongr_orientationLineFiberProduct_comm`: the sign of exchanging the
  factors.
* `TauCeti.orientationLineCongr_orientationLineFiberProduct_assoc`: associativity.
* `TauCeti.orientationLineCongrOfMap_transverse_orientationLineFiberProduct_left`,
  `TauCeti.orientationLineCongrOfMap_transverse_orientationLineFiberProduct_right`: the boundary
  formula.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, Section 6.2 (fibre products of Morse–Bott trajectory spaces
  over critical submanifolds, and the orientation local systems of the negative bundles).
-/

public section

open Module LinearMap

namespace TauCeti

variable {R : Type*} [CommRing R] {K X Y T : Type*} [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup T] [Module K T] [FiniteDimensional K X] [FiniteDimensional K Y]
  [FiniteDimensional K T] {α : X →ₗ[K] T} {β : Y →ₗ[K] T} {x y t q : ℕ}

omit [LinearOrder K] [IsStrictOrderedRing K] [FiniteDimensional K T] in
/-- `LinearMap.finrank_ker_coprod_neg_add` in terms of the dimensions `x`, `y`, `t` and `q`, as the
cardinality of the index type of the orientations of the fibre product. -/
private theorem card_fin_eq_finrank_ker (h : Function.Surjective (α.coprod (-β)))
    (hx : finrank K X = x) (hy : finrank K Y = y) (ht : finrank K T = t) (hq : q + t = x + y) :
    Fintype.card (Fin q) = finrank K (ker (α.coprod (-β))) := by
  have := finrank_ker_coprod_neg_add h
  rw [Fintype.card_fin]
  omega

variable (R) in
/-- **The coefficient transport of a transverse fibre product.** For transverse `α : X → T` and
`β : Y → T`, with fibre product `Q = {(ξ, η) | α ξ = β η}`, the trilinear map
`o(X) × o(T) × o(Y) → o(Q)` of orientation lines sending `(g, k, l)` to the function whose value at
the fibre product orientation of `ox`, `oy` and `ot` (`Orientation.fiberProduct`) is
`g ox * k ot * l oy` (`TauCeti.orientationLineFiberProduct_apply_fiberProduct`). The factors are in
the order `[X][T]^∨[Y]` of the fibre product convention. -/
noncomputable def orientationLineFiberProduct (h : Function.Surjective (α.coprod (-β)))
    (hx : finrank K X = x) (hy : finrank K Y = y) (ht : finrank K T = t) (hq : q + t = x + y) :
    orientationLine R K X (Fin x) →ₗ[R] orientationLine R K T (Fin t) →ₗ[R]
      orientationLine R K Y (Fin y) →ₗ[R] orientationLine R K (ker (α.coprod (-β))) (Fin q) :=
  let ox := (finBasisOfFinrankEq K X hx).orientation
  let oy := (finBasisOfFinrankEq K Y hy).orientation
  let ot := (finBasisOfFinrankEq K T ht).orientation
  -- The transport of `l` for fixed `g` and `k` is `g ox * k ot` times the identification of
  -- `o(Y)` with `o(Q)` matching the values at `oy` and at the fibre product orientation.
  let L := ((Orientation.fiberProduct h ox oy ot hx hy ht hq).orientationLineEquiv R
    (card_fin_eq_finrank_ker h hx hy ht hq)).symm.toLinearMap ∘ₗ
      (oy.orientationLineEquiv R ((Fintype.card_fin y).trans hy.symm)).toLinearMap
  LinearMap.mk₂ R
    (fun g k ↦ ((g : Orientation K X (Fin x) → R) ox * (k : Orientation K T (Fin t) → R) ot) • L)
    (fun _ _ _ ↦ by simp [add_mul, add_smul])
    (fun _ _ _ ↦ by simp [mul_assoc, mul_smul])
    (fun _ _ _ ↦ by simp [mul_add, add_smul])
    (fun _ _ _ ↦ by simp [mul_left_comm, mul_smul])

variable (h : Function.Surjective (α.coprod (-β))) (hx : finrank K X = x) (hy : finrank K Y = y)
  (ht : finrank K T = t) (hq : q + t = x + y)

/-- **The coefficient transport at a fibre product orientation**: the transport of `(g, k, l)`
takes the value `g ox * k ot * l oy` at the fibre product orientation of `ox`, `oy` and `ot`. -/
@[simp]
theorem orientationLineFiberProduct_apply_fiberProduct (g : orientationLine R K X (Fin x))
    (k : orientationLine R K T (Fin t)) (l : orientationLine R K Y (Fin y))
    (ox : Orientation K X (Fin x)) (oy : Orientation K Y (Fin y)) (ot : Orientation K T (Fin t)) :
    (orientationLineFiberProduct R h hx hy ht hq g k l :
        Orientation K (ker (α.coprod (-β))) (Fin q) → R)
        (Orientation.fiberProduct h ox oy ot hx hy ht hq) =
      (g : Orientation K X (Fin x) → R) ox * (k : Orientation K T (Fin t) → R) ot *
        (l : Orientation K Y (Fin y) → R) oy := by
  -- Each orientation is the reference orientation of the definition or its opposite, and
  -- reversing one of them reverses both sides.
  rcases (finBasisOfFinrankEq K X hx).orientation_eq_or_eq_neg ox with rfl | rfl <;>
  rcases (finBasisOfFinrankEq K Y hy).orientation_eq_or_eq_neg oy with rfl | rfl <;>
  rcases (finBasisOfFinrankEq K T ht).orientation_eq_or_eq_neg ot with rfl | rfl <;>
  simp [orientationLineFiberProduct, mul_assoc]

/-- **The coefficient transport sends generators to a generator**: the elements with value `1` at
`ox`, `ot` and `oy` go to the element with value `1` at the fibre product orientation. -/
theorem orientationLineFiberProduct_eq_orientationLineEquiv_symm_one (ox : Orientation K X (Fin x))
    (oy : Orientation K Y (Fin y)) (ot : Orientation K T (Fin t)) :
    orientationLineFiberProduct R h hx hy ht hq
        ((ox.orientationLineEquiv R ((Fintype.card_fin _).trans hx.symm)).symm 1)
        ((ot.orientationLineEquiv R ((Fintype.card_fin _).trans ht.symm)).symm 1)
        ((oy.orientationLineEquiv R ((Fintype.card_fin _).trans hy.symm)).symm 1) =
      ((Orientation.fiberProduct h ox oy ot hx hy ht hq).orientationLineEquiv R
        (by have := finrank_ker_coprod_neg_add h; rw [Fintype.card_fin]; omega)).symm 1 :=
  orientationLine_ext (card_fin_eq_finrank_ker h hx hy ht hq)
    (Orientation.fiberProduct h ox oy ot hx hy ht hq) (by simp)

/-- **Exchanging the factors of the coefficient transport.** Transported along the exchange
`X ×_T Y ≃ Y ×_T X`, the transport of `(g, k, l)` is
`(-1) ^ (dim X · dim Y + dim T · (dim X + dim Y) + dim T)` times the transport of `(l, k, g)` for
the fibre product of `β` and `α` (`Orientation.map_fiberProduct_comm`). -/
theorem orientationLineCongr_orientationLineFiberProduct_comm (g : orientationLine R K X (Fin x))
    (k : orientationLine R K T (Fin t)) (l : orientationLine R K Y (Fin y)) :
    ((LinearEquiv.prodComm K X Y).ofSubmodules _ _
        (map_prodComm_ker_coprod_neg α β)).orientationLineCongr R
        (orientationLineFiberProduct R h hx hy ht hq g k l) =
      (-1 : R) ^ (x * y + t * (x + y) + t) •
        orientationLineFiberProduct R (surjective_coprod_neg_comm α β h) hy hx ht
          (hq.trans (add_comm x y)) l k g := by
  obtain ⟨ox⟩ := Orientation.nonempty_of_card_eq_finrank (𝕜 := K) (M := X)
    ((Fintype.card_fin _).trans hx.symm)
  obtain ⟨oy⟩ := Orientation.nonempty_of_card_eq_finrank (𝕜 := K) (M := Y)
    ((Fintype.card_fin _).trans hy.symm)
  obtain ⟨ot⟩ := Orientation.nonempty_of_card_eq_finrank (𝕜 := K) (M := T)
    ((Fintype.card_fin _).trans ht.symm)
  refine orientationLine_ext (card_fin_eq_finrank_ker (surjective_coprod_neg_comm α β h) hy hx ht
    (hq.trans (add_comm x y))) (Orientation.map (Fin q) ((LinearEquiv.prodComm K X Y).ofSubmodules
      _ _ (map_prodComm_ker_coprod_neg α β)) (Orientation.fiberProduct h ox oy ot hx hy ht hq)) ?_
  rw [LinearEquiv.orientationLineCongr_apply_map, orientationLineFiberProduct_apply_fiberProduct,
    Orientation.map_fiberProduct_comm, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
    orientationLine_apply_neg_one_pow_smul, orientationLineFiberProduct_apply_fiberProduct,
    ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul]
  ring

/-! ### Associativity -/

section Assoc

variable {Z S : Type*} [AddCommGroup Z] [Module K Z] [AddCommGroup S] [Module K S]
  [FiniteDimensional K Z] [FiniteDimensional K S] {γ : Y →ₗ[K] S} {δ : Z →ₗ[K] S}
  {z s q₁ q₂ r : ℕ}

/-- **Associativity of the coefficient transports.** For `α : X → T`, `β : Y → T`, `γ : Y → S` and
`δ : Z → S`, the reassociation `(X ×_T Y) ×_S Z ≃ X ×_T (Y ×_S Z)`
(`LinearMap.fiberProductAssoc`) carries the transport of the transport of `(g, k, l)` with
`(m, n)` to the transport of `g`, `k` and the transport of `(l, m, n)`, with no sign: both are
the coefficient form of `[X][T]^∨[Y][S]^∨[Z]` (`Orientation.map_fiberProduct_assoc`). -/
theorem orientationLineCongr_orientationLineFiberProduct_assoc
    (h₁ : Function.Surjective (α.coprod (-β)))
    (h₁₂ : Function.Surjective
      ((γ ∘ₗ snd K X Y ∘ₗ (ker (α.coprod (-β))).subtype).coprod (-δ)))
    (hx : finrank K X = x) (hy : finrank K Y = y) (hz : finrank K Z = z) (ht : finrank K T = t)
    (hs : finrank K S = s) (hq₁ : q₁ + t = x + y) (hr₁ : r + s = q₁ + z)
    (hq₂ : q₂ + s = y + z) (hr₂ : r + t = x + q₂) (g : orientationLine R K X (Fin x))
    (k : orientationLine R K T (Fin t)) (l : orientationLine R K Y (Fin y))
    (m : orientationLine R K S (Fin s)) (n : orientationLine R K Z (Fin z)) :
    (fiberProductAssoc α β γ δ).orientationLineCongr
        (M := ker ((γ ∘ₗ snd K X Y ∘ₗ (ker (α.coprod (-β))).subtype).coprod (-δ)))
        (N := ker (α.coprod (-(β ∘ₗ fst K Y Z ∘ₗ (ker (γ.coprod (-δ))).subtype)))) R
        (orientationLineFiberProduct R h₁₂
          (by have := finrank_ker_coprod_neg_add h₁; omega) hz hs hr₁
          (orientationLineFiberProduct R h₁ hx hy ht hq₁ g k l) m n) =
      orientationLineFiberProduct R (β := β ∘ₗ fst K Y Z ∘ₗ (ker (γ.coprod (-δ))).subtype)
        (surjective_coprod_neg_assoc_outer h₁ h₁₂) hx
        (by have := finrank_ker_coprod_neg_add (surjective_coprod_of_comp_left h₁₂); omega) ht
        hr₂ g k
        (orientationLineFiberProduct R (surjective_coprod_of_comp_left h₁₂) hy hz hs hq₂ l m n)
    := by
  obtain ⟨ox⟩ := Orientation.nonempty_of_card_eq_finrank (𝕜 := K) (M := X)
    ((Fintype.card_fin _).trans hx.symm)
  obtain ⟨oy⟩ := Orientation.nonempty_of_card_eq_finrank (𝕜 := K) (M := Y)
    ((Fintype.card_fin _).trans hy.symm)
  obtain ⟨oz⟩ := Orientation.nonempty_of_card_eq_finrank (𝕜 := K) (M := Z)
    ((Fintype.card_fin _).trans hz.symm)
  obtain ⟨ot⟩ := Orientation.nonempty_of_card_eq_finrank (𝕜 := K) (M := T)
    ((Fintype.card_fin _).trans ht.symm)
  obtain ⟨os⟩ := Orientation.nonempty_of_card_eq_finrank (𝕜 := K) (M := S)
    ((Fintype.card_fin _).trans hs.symm)
  have hQ₂ : finrank K (ker (γ.coprod (-δ))) = q₂ := by
    have := finrank_ker_coprod_neg_add (surjective_coprod_of_comp_left h₁₂)
    omega
  have hR₂ := card_fin_eq_finrank_ker (β := β ∘ₗ fst K Y Z ∘ₗ (ker (γ.coprod (-δ))).subtype)
    (surjective_coprod_neg_assoc_outer h₁ h₁₂) hx hQ₂ ht hr₂
  -- Evaluate both sides at the fibre product orientation `[X][T]^∨([Y][S]^∨[Z])`, which is the
  -- image of `([X][T]^∨[Y])[S]^∨[Z]` under the reassociation.
  refine orientationLine_ext
    (M := ker (α.coprod (-(β ∘ₗ fst K Y Z ∘ₗ (ker (γ.coprod (-δ))).subtype)))) hR₂
    (Orientation.fiberProduct (β := β ∘ₗ fst K Y Z ∘ₗ (ker (γ.coprod (-δ))).subtype)
      (surjective_coprod_neg_assoc_outer h₁ h₁₂) ox
      (Orientation.fiberProduct (surjective_coprod_of_comp_left h₁₂) oy oz os hy hz hs hq₂) ot hx
      hQ₂ ht hr₂) ?_
  conv_lhs => rw [← Orientation.map_fiberProduct_assoc (h₁ := h₁) (h₁₂ := h₁₂) (ox := ox)
    (oy := oy) (oz := oz) (ot := ot) (os := os) (hx := hx) (hy := hy) (hz := hz) (ht := ht)
    (hs := hs) (hq := hq₁) (hq₁ := hq₁) (hr₁ := hr₁) (hq₂ := hq₂) (hr₂ := hr₂)]
  rw [LinearEquiv.orientationLineCongr_apply_map, orientationLineFiberProduct_apply_fiberProduct,
    orientationLineFiberProduct_apply_fiberProduct, orientationLineFiberProduct_apply_fiberProduct,
    orientationLineFiberProduct_apply_fiberProduct]
  ring

end Assoc

/-! ### Boundaries -/

section Boundary

/-- **The boundary of the coefficient transport along the first factor.** Let `p` be a hyperplane
in `X`, with `α ∘ p.subtype` transverse to `β`, and let `v` be a vector of the fibre product
`Q = X ×_T Y` with `v.1 ∉ p`. Transporting the coefficient transport of `(g, k, l)` along the
boundary orientation of `p ×_T Y` induced by `v` gives the coefficient transport of
`(g', k, l)`, where `g'` is the transport of `g` along the boundary orientation of `p` induced by
`v.1` (`Orientation.transverse_fiberProduct_left`). This is the first term of the boundary formula
`∂(X ×_T Y) = (∂X) ×_T Y + (-1) ^ (dim X + dim T) X ×_T ∂Y`. -/
theorem orientationLineCongrOfMap_transverse_orientationLineFiberProduct_left
    {p : Submodule K X} (h : Function.Surjective ((α ∘ₗ p.subtype).coprod (-β)))
    {v : ker (α.coprod (-β))} (hv₁ : (v : X × Y).1 ∉ p) (hX : finrank K X = x + 1)
    (hp : finrank K p = x) (hy : finrank K Y = y) (ht : finrank K T = t) (hq : q + t = x + y)
    (hQ : finrank K (ker (α.coprod (-β))) = q + 1)
    (hW : finrank K (range (fiberProductInclusionLeft α β p)) = q)
    (g : orientationLine R K X (Fin (x + 1))) (k : orientationLine R K T (Fin t))
    (l : orientationLine R K Y (Fin y)) :
    orientationLineCongrOfMap R
        (·.transverse hQ hW (mt mem_range_fiberProductInclusionLeft.1 hv₁))
        ((Fintype.card_fin _).trans hQ.symm) ((Fintype.card_fin _).trans hW.symm)
        (orientationLineFiberProduct R (surjective_coprod_of_comp_left h) hX hy ht (by omega)
          g k l) =
      (LinearEquiv.ofInjective _ (fiberProductInclusionLeft_injective p)).orientationLineCongr
        (N := range (fiberProductInclusionLeft α β p)) R
        (orientationLineFiberProduct R h hp hy ht hq
          (orientationLineCongrOfMap R (·.transverse hX hp hv₁) ((Fintype.card_fin _).trans hX.symm)
            ((Fintype.card_fin _).trans hp.symm) g) k l) := by
  obtain ⟨ox⟩ := Orientation.nonempty_of_card_eq_finrank (𝕜 := K) (M := X)
    ((Fintype.card_fin _).trans hX.symm)
  obtain ⟨oy⟩ := Orientation.nonempty_of_card_eq_finrank (𝕜 := K) (M := Y)
    ((Fintype.card_fin _).trans hy.symm)
  obtain ⟨ot⟩ := Orientation.nonempty_of_card_eq_finrank (𝕜 := K) (M := T)
    ((Fintype.card_fin _).trans ht.symm)
  have hv := mt mem_range_fiberProductInclusionLeft.1 hv₁
  refine orientationLine_ext (M := range (fiberProductInclusionLeft α β p))
    ((Fintype.card_fin _).trans hW.symm)
    ((Orientation.fiberProduct (surjective_coprod_of_comp_left h) ox oy ot hX hy ht
      (by omega)).transverse hQ hW hv) ?_
  rw [orientationLineCongrOfMap_apply_map _ _ _ (Orientation.transverse_neg · hQ hW hv),
    orientationLineFiberProduct_apply_fiberProduct, Orientation.transverse_fiberProduct_left h hv₁
      ox oy ot hX hp hy ht hq hQ hW, LinearEquiv.orientationLineCongr_apply_map,
    orientationLineFiberProduct_apply_fiberProduct,
    orientationLineCongrOfMap_apply_map _ _ _ (Orientation.transverse_neg · hX hp hv₁)]

/-- **The boundary of the coefficient transport along the second factor.** Let `p` be a
hyperplane in `Y`, with `α` transverse to `β ∘ p.subtype`, and let `v` be a vector of the fibre
product `Q = X ×_T Y` with `v.2 ∉ p`. Transporting the coefficient transport of `(g, k, l)` along
the boundary orientation of `X ×_T p` induced by `v` gives `(-1) ^ (dim X + dim T)` times the
coefficient transport of `(g, k, l')`, where `l'` is the transport of `l` along the boundary
orientation of `p` induced by `v.2` (`Orientation.transverse_fiberProduct_right`). This is the
second term of the boundary formula
`∂(X ×_T Y) = (∂X) ×_T Y + (-1) ^ (dim X + dim T) X ×_T ∂Y`. -/
theorem orientationLineCongrOfMap_transverse_orientationLineFiberProduct_right
    {p : Submodule K Y} (h : Function.Surjective (α.coprod (-(β ∘ₗ p.subtype))))
    {v : ker (α.coprod (-β))} (hv₂ : (v : X × Y).2 ∉ p) (hx : finrank K X = x)
    (hY : finrank K Y = y + 1) (hp : finrank K p = y) (ht : finrank K T = t) (hq : q + t = x + y)
    (hQ : finrank K (ker (α.coprod (-β))) = q + 1)
    (hW : finrank K (range (fiberProductInclusionRight α β p)) = q)
    (g : orientationLine R K X (Fin x)) (k : orientationLine R K T (Fin t))
    (l : orientationLine R K Y (Fin (y + 1))) :
    orientationLineCongrOfMap R
        (·.transverse hQ hW (mt mem_range_fiberProductInclusionRight.1 hv₂))
        ((Fintype.card_fin _).trans hQ.symm) ((Fintype.card_fin _).trans hW.symm)
        (orientationLineFiberProduct R (surjective_coprod_neg_of_comp_right h) hx hY ht (by omega)
          g k l) =
      (-1 : R) ^ (x + t) •
        (LinearEquiv.ofInjective _ (fiberProductInclusionRight_injective p)).orientationLineCongr
          (N := range (fiberProductInclusionRight α β p)) R
          (orientationLineFiberProduct R h hx hp ht hq g k
            (orientationLineCongrOfMap R (·.transverse hY hp hv₂)
              ((Fintype.card_fin _).trans hY.symm) ((Fintype.card_fin _).trans hp.symm) l)) := by
  obtain ⟨ox⟩ := Orientation.nonempty_of_card_eq_finrank (𝕜 := K) (M := X)
    ((Fintype.card_fin _).trans hx.symm)
  obtain ⟨oy⟩ := Orientation.nonempty_of_card_eq_finrank (𝕜 := K) (M := Y)
    ((Fintype.card_fin _).trans hY.symm)
  obtain ⟨ot⟩ := Orientation.nonempty_of_card_eq_finrank (𝕜 := K) (M := T)
    ((Fintype.card_fin _).trans ht.symm)
  have hv := mt mem_range_fiberProductInclusionRight.1 hv₂
  -- Evaluate both sides at the image of the fibre product orientation of `ox`, the boundary
  -- orientation of `p` and `ot`, which is the boundary orientation of the fibre product of
  -- `(-1) ^ (x + t) • ox`, `oy` and `ot`.
  have key : Orientation.map (Fin q) (LinearEquiv.ofInjective _
      (fiberProductInclusionRight_injective p))
        (Orientation.fiberProduct h ox (oy.transverse hY hp hv₂) ot hx hp ht hq) =
      (Orientation.fiberProduct (surjective_coprod_neg_of_comp_right h) ((-1 : Kˣ) ^ (x + t) • ox)
        oy ot hx hY ht (by omega)).transverse hQ hW hv := by
    rw [Orientation.fiberProduct_units_smul_left, Orientation.transverse_units_smul,
      Orientation.transverse_fiberProduct_right h hv₂ ox oy ot hx hY hp ht hq hQ hW, smul_smul,
      ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_smul]
  refine orientationLine_ext (M := range (fiberProductInclusionRight α β p))
    ((Fintype.card_fin _).trans hW.symm) (Orientation.map (Fin q) (LinearEquiv.ofInjective _
      (fiberProductInclusionRight_injective p))
        (Orientation.fiberProduct h ox (oy.transverse hY hp hv₂) ot hx hp ht hq)) ?_
  conv_lhs => rw [key]
  rw [orientationLineCongrOfMap_apply_map _ _ _ (Orientation.transverse_neg · hQ hW hv),
    orientationLineFiberProduct_apply_fiberProduct, orientationLine_apply_neg_one_pow_smul,
    Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, LinearEquiv.orientationLineCongr_apply_map,
    orientationLineFiberProduct_apply_fiberProduct,
    orientationLineCongrOfMap_apply_map _ _ _ (Orientation.transverse_neg · hY hp hv₂)]
  ring

end Boundary

end TauCeti
