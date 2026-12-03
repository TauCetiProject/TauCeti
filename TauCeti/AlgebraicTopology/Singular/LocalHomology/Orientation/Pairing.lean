/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Transport
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory

/-!
# The canonical self-pairing of the orientation local system

Let `M` be a Hausdorff space modelled on a real normed space `E` of finite dimension `d`, a
topological manifold without boundary. Its integral orientation local system has fibre the local
homology `o(x) = H_d(M, M ∖ {x}; ℤ)` at `x`, an infinite cyclic group with the two local
orientations as generators, and transport along path classes
(`TauCeti.localHomologySystem` in degree `d`). This file constructs the canonical perfect pairing
`o(x) ⊗ o(x) ≃ ℤ` (`TauCeti.localOrientationPairing`). Written in the coordinates
`a = c • z`, `b = c' • z` of a local orientation `z`, it sends `a ⊗ b` to `c * c'`
(`TauCeti.localOrientationPairing_tmul`). Reversing `z` negates both coordinates, so the pairing
does not depend on `z`, and it needs no orientation of `M`: it is defined on every manifold,
orientable or not. It is normalized by `z ⊗ z ↦ 1` for every local orientation `z`
(`TauCeti.localOrientationPairing_tmul_self`), which characterizes it
(`TauCeti.eq_localOrientationPairing_of_tmul_self`).

The pairing is natural: every isomorphism between the local homology groups of two manifolds, each
in its own dimension, carries local orientations to local orientations, and so preserves the
pairing (`TauCeti.localOrientationPairing_map_tmul`). In particular it is invariant under transport
along path classes (`TauCeti.localOrientationPairing_localHomologyTransport_tmul`), so for spaces in
the lowest universe the tensor square of the orientation local system is canonically the constant
system on the coefficients (`TauCeti.localHomologySystemTensorSelfIso`). The canonical element
`z ⊗ z` of the tensor square, the inverse image of `1`, is therefore a transport-invariant section
defined without choosing an orientation
(`TauCeti.localHomologySystemTensorSelfIso_inv_app_one`).

## Main definitions

* `TauCeti.localOrientationPairing`: the pairing `o(x) ⊗ o(x) ≃ ℤ`.
* `TauCeti.localHomologySystemTensorSelfIso`: the tensor square of the orientation local system
  is isomorphic to the constant system on the coefficients.

## Main results

* `TauCeti.localOrientationPairing_tmul_self`: the pairing sends `z ⊗ z` to `1` for every local
  orientation `z`.
* `TauCeti.eq_localOrientationPairing_of_tmul_self`: this normalization characterizes it.
* `TauCeti.localOrientationPairing_map_tmul`: isomorphisms of local homology groups preserve the
  pairing.
* `TauCeti.localOrientationPairing_localHomologyTransport_tmul`: transport preserves the pairing.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.3 (local orientations) and Section 3.H (the
  orientation local system).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Module
open scoped TensorProduct

universe w

namespace TauCeti

variable {M E : Type w} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] {d : ℕ}

/-- The coordinate of a class with respect to a local orientation `z` is the integer `c` with
`c • z` equal to the class. -/
private lemma coord_smul (hd : finrank ℝ E = d) {x : M} (z : LocalOrientation M x d)
    (a : localHomology (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ)) ({x} : Set M) d) :
    (LocalOrientation.linearEquiv hd z).symm a • z.val = a := by
  rw [← LocalOrientation.linearEquiv_apply hd z, LinearEquiv.apply_symm_apply]

/-- Reversing the local orientation negates the coordinates. -/
private lemma coord_neg (hd : finrank ℝ E = d) {x : M} (z : LocalOrientation M x d)
    (a : localHomology (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ)) ({x} : Set M) d) :
    (LocalOrientation.linearEquiv hd (-z)).symm a =
      -(LocalOrientation.linearEquiv hd z).symm a := by
  rw [LinearEquiv.symm_apply_eq, LocalOrientation.linearEquiv_apply, LocalOrientation.coe_neg,
    neg_zsmul, zsmul_neg, neg_neg, coord_smul]

/-- The pairing computed in the coordinates of one local orientation. -/
private def pairingOf (hd : finrank ℝ E = d) {x : M} (z : LocalOrientation M x d) :
    localHomology (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ)) ({x} : Set M) d ⊗[ℤ]
      localHomology (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ)) ({x} : Set M) d ≃+ ℤ :=
  -- The tensor product carries two `ℤ`-module structures, its own and `AddCommGroup.toIntModule`,
  -- which agree only propositionally. Composing as linear equivalences without an expected type
  -- keeps the tensor product's own structure; the additive equivalence forgets it.
  let e := TensorProduct.congr (LocalOrientation.linearEquiv hd z).symm
    (LocalOrientation.linearEquiv hd z).symm ≪≫ₗ TensorProduct.lid ℤ ℤ
  { e.toEquiv with map_add' := map_add e }

private lemma pairingOf_tmul (hd : finrank ℝ E = d) {x : M} (z : LocalOrientation M x d)
    (a b : localHomology (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ)) ({x} : Set M) d) :
    pairingOf hd z (a ⊗ₜ b) =
      (LocalOrientation.linearEquiv hd z).symm a * (LocalOrientation.linearEquiv hd z).symm b := by
  simp [pairingOf]

/-- The pairing does not depend on the local orientation used to compute it. -/
private lemma pairingOf_eq (hd : finrank ℝ E = d) {x : M} (z z' : LocalOrientation M x d) :
    pairingOf hd z' = pairingOf hd z := by
  rcases LocalOrientation.eq_or_eq_neg_of_finrank_eq hd z z' with rfl | rfl
  · rfl
  · ext t
    induction t using TensorProduct.inductionOn with
    | tmul a b => rw [pairingOf_tmul, pairingOf_tmul, coord_neg, coord_neg, neg_mul_neg]
    | add s t hs ht => rw [map_add, map_add, hs, ht]

/-- **The orientation pairing.** On a manifold of dimension `d`, the integral local homology
`o(x) = H_d(M, M ∖ {x}; ℤ)` at `x` is paired with itself by `c • z ⊗ c' • z ↦ c * c'`, for a
local orientation `z` at `x`. The result does not depend on `z`, since the other local orientation
`-z` negates both coordinates (`TauCeti.localOrientationPairing_tmul`). -/
def localOrientationPairing (hd : finrank ℝ E = d) (x : M) :
    localHomology (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ)) ({x} : Set M) d ⊗[ℤ]
      localHomology (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ)) ({x} : Set M) d ≃+ ℤ :=
  pairingOf hd (Classical.choice (LocalOrientation.nonempty hd x))

/-- The orientation pairing multiplies the coordinates of its two arguments with respect to any
local orientation `z`. -/
theorem localOrientationPairing_tmul (hd : finrank ℝ E = d) {x : M} (z : LocalOrientation M x d)
    (a b : localHomology (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ)) ({x} : Set M) d) :
    localOrientationPairing hd x (a ⊗ₜ b) =
      (LocalOrientation.linearEquiv hd z).symm a * (LocalOrientation.linearEquiv hd z).symm b := by
  rw [localOrientationPairing, pairingOf_eq hd z, pairingOf_tmul]

/-- The orientation pairing of integral multiples of a local orientation `z` multiplies the
multiplicities. -/
@[simp]
theorem localOrientationPairing_zsmul_tmul_zsmul (hd : finrank ℝ E = d) {x : M}
    (z : LocalOrientation M x d) (c c' : ℤ) :
    localOrientationPairing hd x ((c • z.val) ⊗ₜ (c' • z.val)) = c * c' := by
  rw [localOrientationPairing_tmul hd z, ← LocalOrientation.linearEquiv_apply hd z c,
    ← LocalOrientation.linearEquiv_apply hd z c', LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]

/-- **Normalization.** The orientation pairing sends `z ⊗ z` to `1` for every local orientation
`z`. -/
@[simp]
theorem localOrientationPairing_tmul_self (hd : finrank ℝ E = d) {x : M}
    (z : LocalOrientation M x d) :
    localOrientationPairing hd x (z.val ⊗ₜ z.val) = 1 := by
  rw [localOrientationPairing_tmul hd z, LocalOrientation.linearEquiv_symm_apply_self, mul_one]

/-- The inverse of the orientation pairing sends `1` to `z ⊗ z`, for either local orientation
`z`. This is the canonical element of the tensor square of the local homology. -/
theorem localOrientationPairing_symm_one (hd : finrank ℝ E = d) {x : M}
    (z : LocalOrientation M x d) :
    (localOrientationPairing hd x).symm 1 = z.val ⊗ₜ z.val := by
  rw [AddEquiv.symm_apply_eq, localOrientationPairing_tmul_self]

/-- The orientation pairing is symmetric. -/
theorem localOrientationPairing_comm (hd : finrank ℝ E = d) {x : M}
    (a b : localHomology (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ)) ({x} : Set M) d) :
    localOrientationPairing hd x (b ⊗ₜ a) = localOrientationPairing hd x (a ⊗ₜ b) := by
  obtain ⟨z⟩ := LocalOrientation.nonempty hd x
  rw [localOrientationPairing_tmul hd z, localOrientationPairing_tmul hd z, mul_comm]

/-- **Uniqueness.** An additive map on the tensor square of the local homology that sends `z ⊗ z`
to `1` for one local orientation `z` is the orientation pairing. -/
theorem eq_localOrientationPairing_of_tmul_self (hd : finrank ℝ E = d) {x : M}
    (z : LocalOrientation M x d)
    (f : localHomology (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ)) ({x} : Set M) d ⊗[ℤ]
      localHomology (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ)) ({x} : Set M) d →+ ℤ)
    (hf : f (z.val ⊗ₜ z.val) = 1) :
    f = (localOrientationPairing hd x).toAddMonoidHom := by
  -- An additive endomorphism of `ℤ` is determined by its value at `1`.
  have h : f.comp (localOrientationPairing hd x).symm.toAddMonoidHom = AddMonoidHom.id ℤ := by
    ext
    simp [localOrientationPairing_symm_one hd z, hf]
  ext t
  simpa using DFunLike.congr_fun h (localOrientationPairing hd x t)

section Naturality

variable {N F : Type w} [TopologicalSpace N] [T2Space N] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [ChartedSpace F N] {d' : ℕ}

/-- **Naturality of the orientation pairing.** An isomorphism `e : o_M(x) ≅ o_N(y)` between the
integral local homology groups of two manifolds, each in its own dimension, carries local
orientations to local orientations, and so preserves the orientation pairing. -/
theorem localOrientationPairing_map_tmul (hd : finrank ℝ E = d) (hd' : finrank ℝ F = d')
    {x : M} {y : N}
    (e : localHomology (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ)) ({x} : Set M) d ≅
      localHomology (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ)) ({y} : Set N) d')
    (a b : localHomology (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ)) ({x} : Set M) d) :
    localOrientationPairing hd' y (e.hom a ⊗ₜ e.hom b) = localOrientationPairing hd x (a ⊗ₜ b) := by
  obtain ⟨z⟩ := LocalOrientation.nonempty hd x
  have h := eq_localOrientationPairing_of_tmul_self hd z
    ((localOrientationPairing hd' y).toAddMonoidHom.comp
      (TensorProduct.map e.hom.hom e.hom.hom : _ →+ _)) (by
        simpa using localOrientationPairing_tmul_self hd' (LocalOrientation.equivOfIso e z))
  simpa using DFunLike.congr_fun h (a ⊗ₜ b)

end Naturality

/-- **Transport invariance of the orientation pairing.** Transport of local homology along a
path class preserves the orientation pairing. -/
@[simp]
theorem localOrientationPairing_localHomologyTransport_tmul (hd : finrank ℝ E = d)
    {x y : FundamentalGroupoid M} (γ : x ⟶ y)
    (a b : localHomology (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ)) ({x.as} : Set M)
      d) :
    localOrientationPairing hd y.as
        (localHomologyTransport (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ)) M E d γ a ⊗ₜ
          localHomologyTransport (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ)) M E d γ b) =
      localOrientationPairing hd x.as (a ⊗ₜ b) :=
  localOrientationPairing_map_tmul hd hd
    ((localHomologySystem (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ)) M E d).mapIso
      (asIso γ)) a b

/-! ### The tensor square of the orientation local system -/

section TensorSquare

variable {M E : Type} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] {d : ℕ}

/-- The component at `x` of the trivialization of the tensor square of the orientation local
system: the orientation pairing, with values in the coefficients `ULift ℤ`. -/
private def tensorSelfEquiv (hd : finrank ℝ E = d) (x : FundamentalGroupoid M) :
    ((localHomologySystem (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) M E d ⊗
      localHomologySystem (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) M E d).obj x :
        Type) ≃ₗ[ℤ] ULift.{0} ℤ :=
  ((localOrientationPairing hd x.as).trans AddEquiv.ulift.symm).toIntLinearEquiv

/-- **The tensor square of the orientation local system is constant.** On a manifold of dimension
`d`, the orientation pairing trivializes the tensor square of the integral orientation local
system: it is isomorphic to the constant system on the coefficients. No orientation of `M` is
chosen. The spaces lie in the lowest universe, where the monoidal structure of `ModuleCat ℤ`
lives. -/
def localHomologySystemTensorSelfIso (hd : finrank ℝ E = d) :
    localHomologySystem (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) M E d ⊗
        localHomologySystem (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) M E d ≅
      (Functor.const (FundamentalGroupoid M)).obj (ModuleCat.of ℤ (ULift.{0} ℤ)) :=
  NatIso.ofComponents (fun x ↦ (tensorSelfEquiv hd x).toModuleIso) (by
    intro x y γ
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a b
    -- The functor-category tensor and `ModuleCat` composition hide the pure tensor from
    -- rewriting. Read this component equation as an equality in the underlying modules.
    change ULift.up (localOrientationPairing hd y.as
        (localHomologyTransport (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) M E d γ a ⊗ₜ
          localHomologyTransport (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) M E d γ
            b)) =
      ULift.up (localOrientationPairing hd x.as (a ⊗ₜ b))
    exact congrArg ULift.up (localOrientationPairing_localHomologyTransport_tmul hd γ a b))

/-- The trivialization of the tensor square of the orientation local system is the orientation
pairing. -/
theorem localHomologySystemTensorSelfIso_hom_app_tmul (hd : finrank ℝ E = d)
    (x : FundamentalGroupoid M)
    (a b : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x.as} : Set M)
      d) :
    ((localHomologySystemTensorSelfIso hd).hom.app x).hom (a ⊗ₜ b) =
      ULift.up (localOrientationPairing hd x.as (a ⊗ₜ b)) :=
  (rfl)

/-- The inverse trivialization sends `1` to `z ⊗ z`, for either local orientation `z` at `x`.
These elements form the canonical transport-invariant section of the tensor square. -/
theorem localHomologySystemTensorSelfIso_inv_app_one (hd : finrank ℝ E = d)
    (x : FundamentalGroupoid M) (z : LocalOrientation M x.as d) :
    ((localHomologySystemTensorSelfIso hd).inv.app x).hom (ULift.up 1) = z.val ⊗ₜ z.val := by
  -- The functor-category and `ModuleCat` wrappers prevent rewriting the inverse component. Its
  -- underlying function is the inverse of the orientation pairing.
  change (localOrientationPairing hd x.as).symm 1 = z.val ⊗ₜ z.val
  exact localOrientationPairing_symm_one hd z

end TensorSquare

end TauCeti
