/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Basic

/-!
# Symplectic isomorphisms of torsion Galois modules

Let `W₁` and `W₂` be elliptic curves over a field `F`, let `K` be a separably closed extension of
`F`, and let `N` be a positive integer invertible in `K`. A *symplectic isomorphism* from `W₁[N]`
to `W₂[N]` is an isomorphism `α : W₁[N](K) ≃ W₂[N](K)` of groups that commutes with the action of
`Gal(K/F)` and preserves the Weil pairing: `e_N(α P, α Q) = e_N(P, Q)`.

The second condition does not follow from the first. Multiplication by an integer `m` prime to `N`
is an equivariant automorphism of `W[N]` that raises the Weil pairing to the power `m²`.

The pairs `(W₂, α)` for fixed `W₁` are the points of the moduli problem whose solution, for
`N ≥ 3`, is a twist of the modular curve `Y(N)`: over a field containing the `N`-th roots of unity
and for `W₁[N]` with trivial Galois action, `α` is a level structure on `W₂` with prescribed Weil
pairing.

## Main definitions

* `WeierstrassCurve.SymplecticTorsionEquiv W₁ W₂ N hN`: the symplectic isomorphisms from `W₁[N]`
  to `W₂[N]`, for `hN : (N : K) ≠ 0`.
* `WeierstrassCurve.SymplecticTorsionEquiv.refl`, `WeierstrassCurve.SymplecticTorsionEquiv.symm`,
  `WeierstrassCurve.SymplecticTorsionEquiv.trans`: the identity, inverses and composites.
* `WeierstrassCurve.SymplecticTorsionEquiv.transport`: transport along isomorphisms of the
  `N`-torsion of `W₁` and `W₂` with that of curves over another field.

## References

* N. Freitas, B. V. Le Hung and S. Siksek, *Elliptic curves over real quadratic fields are
  modular*, Invent. Math. 201 (2015), §6.
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.8.
-/

public section

open TauCeti.Isogeny
open scoped WeierstrassCurve

namespace WeierstrassCurve

variable {F K : Type*} [Field F] [Field K] [DecidableEq K] [Algebra F K] [IsSepClosed K]

/-- **Symplectic isomorphisms of torsion Galois modules.** For elliptic curves `W₁` and `W₂` over
`F` and a separably closed extension `K` of `F` in which `N` is invertible, an element of
`SymplecticTorsionEquiv W₁ W₂ N hN` is an isomorphism from the `N`-torsion of `W₁` over `K` to that
of `W₂` that commutes with the action of the `F`-automorphisms of `K` and preserves the Weil
pairing. -/
structure SymplecticTorsionEquiv (W₁ W₂ : WeierstrassCurve F) [W₁.IsElliptic] [W₂.IsElliptic]
    (N : ℕ) [NeZero N] (hN : (N : K) ≠ 0) extends
    AddSubgroup.torsionBy (W₁⁄K).toAffine.Point (N : ℤ) ≃+
      AddSubgroup.torsionBy (W₂⁄K).toAffine.Point (N : ℤ) where
  /-- The isomorphism commutes with the Galois actions. Use
  `WeierstrassCurve.SymplecticTorsionEquiv.map_torsionGaloisAction`. -/
  map_torsionGaloisAction' (σ : K ≃ₐ[F] K)
    (P : AddSubgroup.torsionBy (W₁⁄K).toAffine.Point (N : ℤ)) :
    toFun (Multiplicative.toAdd (W₁.torsionGaloisAction N σ) P) =
      Multiplicative.toAdd (W₂.torsionGaloisAction N σ) (toFun P)
  /-- The isomorphism preserves the Weil pairing. Use
  `WeierstrassCurve.SymplecticTorsionEquiv.weilPairing_map`. -/
  weilPairing_map' (P Q : AddSubgroup.torsionBy (W₁⁄K).toAffine.Point (N : ℤ)) :
    weilPairing (W₂⁄K) N hN (toFun P) (toFun Q) = weilPairing (W₁⁄K) N hN P Q

namespace SymplecticTorsionEquiv

variable {W₁ W₂ W₃ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic] [W₃.IsElliptic]
  {N : ℕ} [NeZero N] {hN : (N : K) ≠ 0}

instance : EquivLike (SymplecticTorsionEquiv W₁ W₂ N hN)
    (AddSubgroup.torsionBy (W₁⁄K).toAffine.Point (N : ℤ))
    (AddSubgroup.torsionBy (W₂⁄K).toAffine.Point (N : ℤ)) where
  coe α := α.toAddEquiv
  inv α := α.toAddEquiv.symm
  left_inv α := α.toAddEquiv.left_inv
  right_inv α := α.toAddEquiv.right_inv
  coe_injective' α β h _ := by
    cases α
    cases β
    congr
    exact DFunLike.coe_injective h

instance : AddEquivClass (SymplecticTorsionEquiv W₁ W₂ N hN)
    (AddSubgroup.torsionBy (W₁⁄K).toAffine.Point (N : ℤ))
    (AddSubgroup.torsionBy (W₂⁄K).toAffine.Point (N : ℤ)) where
  map_add α := α.toAddEquiv.map_add

@[ext]
theorem ext {α β : SymplecticTorsionEquiv W₁ W₂ N hN} (h : ∀ P, α P = β P) : α = β :=
  DFunLike.ext α β h

@[simp]
theorem coe_toAddEquiv (α : SymplecticTorsionEquiv W₁ W₂ N hN) : ⇑α.toAddEquiv = α :=
  (rfl)

@[simp]
theorem coe_mk (e : AddSubgroup.torsionBy (W₁⁄K).toAffine.Point (N : ℤ) ≃+
      AddSubgroup.torsionBy (W₂⁄K).toAffine.Point (N : ℤ)) (h₁ h₂) :
    ⇑(⟨e, h₁, h₂⟩ : SymplecticTorsionEquiv W₁ W₂ N hN) = e :=
  (rfl)

theorem toAddEquiv_injective :
    Function.Injective (toAddEquiv : SymplecticTorsionEquiv W₁ W₂ N hN → _) :=
  fun α β h ↦ ext fun P ↦ by rw [← coe_toAddEquiv, h, coe_toAddEquiv]

/-- A symplectic isomorphism commutes with the Galois actions. -/
@[simp]
theorem map_torsionGaloisAction (α : SymplecticTorsionEquiv W₁ W₂ N hN) (σ : K ≃ₐ[F] K)
    (P : AddSubgroup.torsionBy (W₁⁄K).toAffine.Point (N : ℤ)) :
    α (Multiplicative.toAdd (W₁.torsionGaloisAction N σ) P) =
      Multiplicative.toAdd (W₂.torsionGaloisAction N σ) (α P) :=
  α.map_torsionGaloisAction' σ P

/-- A symplectic isomorphism preserves the Weil pairing. -/
@[simp]
theorem weilPairing_map (α : SymplecticTorsionEquiv W₁ W₂ N hN)
    (P Q : AddSubgroup.torsionBy (W₁⁄K).toAffine.Point (N : ℤ)) :
    weilPairing (W₂⁄K) N hN (α P) (α Q) = weilPairing (W₁⁄K) N hN P Q :=
  α.weilPairing_map' P Q

variable (W₁ N hN) in
/-- The identity of `W[N]` is a symplectic isomorphism. -/
def refl : SymplecticTorsionEquiv W₁ W₁ N hN where
  __ := AddEquiv.refl _
  map_torsionGaloisAction' _ _ := rfl
  weilPairing_map' _ _ := rfl

@[simp]
theorem refl_apply (P : AddSubgroup.torsionBy (W₁⁄K).toAffine.Point (N : ℤ)) :
    refl W₁ N hN P = P :=
  (rfl)

@[simp]
theorem toAddEquiv_refl : (refl W₁ N hN).toAddEquiv = AddEquiv.refl _ :=
  (rfl)

/-- The inverse of a symplectic isomorphism. -/
def symm (α : SymplecticTorsionEquiv W₁ W₂ N hN) : SymplecticTorsionEquiv W₂ W₁ N hN where
  __ := α.toAddEquiv.symm
  map_torsionGaloisAction' σ P := α.toAddEquiv.symm_apply_eq.mpr <|
    .symm <| (α.map_torsionGaloisAction σ _).trans <|
      congrArg _ (α.toAddEquiv.apply_symm_apply P)
  weilPairing_map' P Q := (α.weilPairing_map _ _).symm.trans <|
    congrArg₂ (weilPairing (W₂⁄K) N hN · ·) (α.toAddEquiv.apply_symm_apply P)
      (α.toAddEquiv.apply_symm_apply Q)

@[simp]
theorem apply_symm_apply (α : SymplecticTorsionEquiv W₁ W₂ N hN)
    (P : AddSubgroup.torsionBy (W₂⁄K).toAffine.Point (N : ℤ)) : α (α.symm P) = P :=
  α.toAddEquiv.apply_symm_apply P

@[simp]
theorem symm_apply_apply (α : SymplecticTorsionEquiv W₁ W₂ N hN)
    (P : AddSubgroup.torsionBy (W₁⁄K).toAffine.Point (N : ℤ)) : α.symm (α P) = P :=
  α.toAddEquiv.symm_apply_apply P

@[simp]
theorem toAddEquiv_symm (α : SymplecticTorsionEquiv W₁ W₂ N hN) :
    α.symm.toAddEquiv = α.toAddEquiv.symm :=
  (rfl)

@[simp]
theorem coe_toAddEquiv_symm (α : SymplecticTorsionEquiv W₁ W₂ N hN) :
    ⇑α.toAddEquiv.symm = α.symm :=
  (rfl)

@[simp]
theorem symm_symm (α : SymplecticTorsionEquiv W₁ W₂ N hN) : α.symm.symm = α :=
  toAddEquiv_injective <| by simp

@[simp]
theorem refl_symm : (refl W₁ N hN).symm = refl W₁ N hN :=
  toAddEquiv_injective <| by simp

/-- The composite of two symplectic isomorphisms. -/
def trans (α : SymplecticTorsionEquiv W₁ W₂ N hN) (β : SymplecticTorsionEquiv W₂ W₃ N hN) :
    SymplecticTorsionEquiv W₁ W₃ N hN where
  __ := α.toAddEquiv.trans β.toAddEquiv
  map_torsionGaloisAction' σ P := by simp
  weilPairing_map' P Q := by simp

@[simp]
theorem trans_apply (α : SymplecticTorsionEquiv W₁ W₂ N hN)
    (β : SymplecticTorsionEquiv W₂ W₃ N hN)
    (P : AddSubgroup.torsionBy (W₁⁄K).toAffine.Point (N : ℤ)) : α.trans β P = β (α P) :=
  (rfl)

@[simp]
theorem toAddEquiv_trans (α : SymplecticTorsionEquiv W₁ W₂ N hN)
    (β : SymplecticTorsionEquiv W₂ W₃ N hN) :
    (α.trans β).toAddEquiv = α.toAddEquiv.trans β.toAddEquiv :=
  (rfl)

theorem trans_assoc {W₄ : WeierstrassCurve F} [W₄.IsElliptic]
    (α : SymplecticTorsionEquiv W₁ W₂ N hN) (β : SymplecticTorsionEquiv W₂ W₃ N hN)
    (γ : SymplecticTorsionEquiv W₃ W₄ N hN) : (α.trans β).trans γ = α.trans (β.trans γ) :=
  ext fun P ↦ by simp

@[simp]
theorem trans_refl (α : SymplecticTorsionEquiv W₁ W₂ N hN) : α.trans (refl W₂ N hN) = α :=
  ext fun P ↦ by simp

@[simp]
theorem refl_trans (α : SymplecticTorsionEquiv W₁ W₂ N hN) : (refl W₁ N hN).trans α = α :=
  ext fun P ↦ by simp

@[simp]
theorem self_trans_symm (α : SymplecticTorsionEquiv W₁ W₂ N hN) :
    α.trans α.symm = refl W₁ N hN :=
  ext fun P ↦ by simp

@[simp]
theorem symm_trans_self (α : SymplecticTorsionEquiv W₁ W₂ N hN) :
    α.symm.trans α = refl W₂ N hN :=
  ext fun P ↦ by simp

/-- **Transport of a symplectic isomorphism.** Let `s₁ : W₁[N] ≃ C₁[N]` and `s₂ : W₂[N] ≃ C₂[N]`
be group isomorphisms with the torsion of curves over another field `k`. If every `σ ∈ Gal(Ω/k)`
corresponds under both to one `g ∈ Gal(K/F)`, and equal values of the Weil pairings of `W₁` and
`W₂` give equal values of those of `C₁` and `C₂`, then `s₂ ∘ α ∘ s₁⁻¹` is a symplectic
isomorphism `C₁[N] ≃ C₂[N]` for every symplectic isomorphism `α : W₁[N] ≃ W₂[N]`. -/
def transport (α : SymplecticTorsionEquiv W₁ W₂ N hN) {k Ω : Type*} [Field k] [Field Ω]
    [DecidableEq Ω] [Algebra k Ω] [IsSepClosed Ω] {C₁ C₂ : WeierstrassCurve k} [C₁.IsElliptic]
    [C₂.IsElliptic] (hΩ : (N : Ω) ≠ 0)
    (s₁ : AddSubgroup.torsionBy (W₁⁄K).toAffine.Point (N : ℤ) ≃+
      AddSubgroup.torsionBy (C₁⁄Ω).toAffine.Point (N : ℤ))
    (s₂ : AddSubgroup.torsionBy (W₂⁄K).toAffine.Point (N : ℤ) ≃+
      AddSubgroup.torsionBy (C₂⁄Ω).toAffine.Point (N : ℤ))
    (hgal : ∀ σ : Ω ≃ₐ[k] Ω, ∃ g : K ≃ₐ[F] K,
      (∀ P, s₁ (Multiplicative.toAdd (W₁.torsionGaloisAction N g) P) =
        Multiplicative.toAdd (C₁.torsionGaloisAction N σ) (s₁ P)) ∧
      ∀ P, s₂ (Multiplicative.toAdd (W₂.torsionGaloisAction N g) P) =
        Multiplicative.toAdd (C₂.torsionGaloisAction N σ) (s₂ P))
    (hweil : ∀ P Q P' Q', weilPairing (W₂⁄K) N hN P' Q' = weilPairing (W₁⁄K) N hN P Q →
      weilPairing (C₂⁄Ω) N hΩ (s₂ P') (s₂ Q') = weilPairing (C₁⁄Ω) N hΩ (s₁ P) (s₁ Q)) :
    SymplecticTorsionEquiv C₁ C₂ N hΩ where
  __ := (s₁.symm.trans α.toAddEquiv).trans s₂
  map_torsionGaloisAction' σ := s₁.surjective.forall.mpr fun P ↦ by
    obtain ⟨g, h₁, h₂⟩ := hgal σ
    simp [← h₁, ← h₂]
  weilPairing_map' := s₁.surjective.forall₂.mpr fun P Q ↦ by
    simpa using hweil P Q (α P) (α Q) (α.weilPairing_map P Q)

/-- The transport of `α` is `s₂ ∘ α ∘ s₁⁻¹`. -/
@[simp]
theorem transport_apply (α : SymplecticTorsionEquiv W₁ W₂ N hN) {k Ω : Type*} [Field k] [Field Ω]
    [DecidableEq Ω] [Algebra k Ω] [IsSepClosed Ω] {C₁ C₂ : WeierstrassCurve k} [C₁.IsElliptic]
    [C₂.IsElliptic] (hΩ : (N : Ω) ≠ 0)
    (s₁ : AddSubgroup.torsionBy (W₁⁄K).toAffine.Point (N : ℤ) ≃+
      AddSubgroup.torsionBy (C₁⁄Ω).toAffine.Point (N : ℤ))
    (s₂ : AddSubgroup.torsionBy (W₂⁄K).toAffine.Point (N : ℤ) ≃+
      AddSubgroup.torsionBy (C₂⁄Ω).toAffine.Point (N : ℤ))
    (hgal : ∀ σ : Ω ≃ₐ[k] Ω, ∃ g : K ≃ₐ[F] K,
      (∀ P, s₁ (Multiplicative.toAdd (W₁.torsionGaloisAction N g) P) =
        Multiplicative.toAdd (C₁.torsionGaloisAction N σ) (s₁ P)) ∧
      ∀ P, s₂ (Multiplicative.toAdd (W₂.torsionGaloisAction N g) P) =
        Multiplicative.toAdd (C₂.torsionGaloisAction N σ) (s₂ P))
    (hweil : ∀ P Q P' Q', weilPairing (W₂⁄K) N hN P' Q' = weilPairing (W₁⁄K) N hN P Q →
      weilPairing (C₂⁄Ω) N hΩ (s₂ P') (s₂ Q') = weilPairing (C₁⁄Ω) N hΩ (s₁ P) (s₁ Q))
    (P : AddSubgroup.torsionBy (C₁⁄Ω).toAffine.Point (N : ℤ)) :
    α.transport hΩ s₁ s₂ hgal hweil P = s₂ (α (s₁.symm P)) :=
  (rfl)

end SymplecticTorsionEquiv

end WeierstrassCurve
