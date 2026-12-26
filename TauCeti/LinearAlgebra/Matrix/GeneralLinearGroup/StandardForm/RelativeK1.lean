/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.Ideal.ClassMap
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.StandardForm.ExtensionConditions
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique
import TauCeti.RingTheory.StableRange.Commutative

/-!
# Extending homomorphisms on `GLₙ(A, I)` to relative `K₁`

Let `A` be a commutative ring in which every nonzero prime ideal is maximal, for example a Dedekind
domain, `I` an ideal of `A` and `n ≥ 1`. A homomorphism `κ : GLₙ(A, I) → C` to a group that
satisfies the conditions `Ideal.ExtensionConditions` of Bass, Milnor and Serre extends to
`GL_{n+1}(A, I)`, and the extension satisfies the same conditions. Iterating gives a family of
homomorphisms on `GL_{n+k}(A, I)` for all `k`, compatible with stabilization and invariant under
conjugation by elementary matrices, and so a homomorphism `K₁(A, I) → C`. Its composite with the
class map `GLₙ(A, I) → K₁(A, I)` is `κ`. For `n ≥ 2` it is the only such homomorphism, because then
the class map is surjective.

For `n ≥ 2` the extension step is that of Bass, Milnor and Serre. For `n = 1` the extension is
`g ↦ κ (det g)`.

## Main definitions

* `Ideal.ExtensionConditions.liftK1`: the homomorphism `K₁(A, I) → C` induced by `κ`.

## Main results

* `Ideal.ExtensionConditions.exists_extension`: `κ` extends to `GL_{n+1}(A, I)`, and the extension
  satisfies the conditions again.
* `Ideal.ExtensionConditions.liftK1_mkGL`: the value of the induced homomorphism at the class of
  `x ∈ GLₙ(A, I)` is `κ x`.
* `Ideal.ExtensionConditions.eq_liftK1`: the induced homomorphism is unique for `n ≥ 2`.
* `Ideal.ExtensionConditions.ker_mkGL_le_ker`: `κ` kills the matrices with trivial class in
  `K₁(A, I)`.

## References

* H. Bass, J. Milnor, J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS **33** (1967), §§8–11.
-/

public section

noncomputable section

open Matrix TauCeti
open TauCeti.idealAlgebraicK1 (liftGL liftGL_mkGL mkGL mkGL_surjective)

namespace Ideal.ExtensionConditions

variable {A : Type*} [CommRing A] [Ring.DimensionLEOne A] {I : Ideal A} {n : ℕ} [NeZero n]
  {C : Type*} [Group C] {κ : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker →* C}

/-- **The extension step in rank one**: every homomorphism on `GL₁(A, I)` extends to `GL₂(A, I)`
through the determinant, and the extension satisfies the conditions of Bass, Milnor and Serre. -/
private theorem exists_extension_one {A : Type*} [CommRing A] {I : Ideal A} {C : Type*} [Group C]
    (κ : (GeneralLinearGroup.map (n := Fin 1) (Ideal.Quotient.mk I)).ker →* C) :
    ∃ ψ : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker →* C,
      I.ExtensionConditions ψ ∧
        ∀ (a : (GeneralLinearGroup.map (n := Fin 1) (Ideal.Quotient.mk I)).ker)
          (x : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker),
          (x : GL (Fin 2) A) = stabilizeGL A (Nat.le_succ 1) a → ψ x = κ a := by
  let δ : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker →*
      (GeneralLinearGroup.map (n := Fin 1) (Ideal.Quotient.mk I)).ker :=
    (((GeneralLinearGroup.scalar (Fin 1)).comp GeneralLinearGroup.det).comp
      (Subgroup.subtype _)).codRestrict _ fun x ↦ by
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.comp_apply,
          GeneralLinearGroup.map_scalar, ← GeneralLinearGroup.map_det, Subgroup.subtype_apply,
          MonoidHom.mem_ker.1 x.property, map_one, map_one]
  have hδ {x x' : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker}
      (h : GeneralLinearGroup.det (x : GL (Fin 2) A) = GeneralLinearGroup.det (x' : GL (Fin 2) A)) :
      κ.comp δ x = κ.comp δ x' :=
    congrArg κ (Subtype.ext (by simp [δ, h]))
  refine ⟨κ.comp δ, ⟨fun t _ x x' h ↦ hδ (Units.ext h.det_eq), fun e _ x x' h ↦ hδ (by simp [h]),
    fun d x x' h ↦ hδ ?_, fun x hx ↦ (hδ (by simp)).trans hx⟩, fun a x hx ↦
      congrArg κ (Subtype.ext (by simp [δ, hx, ← GeneralLinearGroup.eq_scalar_det]))⟩
  rw [h, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]

/-- **The extension step**: a homomorphism on `GLₙ(A, I)`, `n ≥ 1`, that satisfies the conditions
of Bass, Milnor and Serre extends along stabilization to a homomorphism on `GL_{n+1}(A, I)` that
satisfies them too. -/
theorem exists_extension (hκ : I.ExtensionConditions κ) :
    ∃ ψ : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker →* C,
      I.ExtensionConditions ψ ∧
        ∀ (a : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker)
          (x : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker),
          (x : GL (Fin (n + 1)) A) = stabilizeGL A n.le_succ a → ψ x = κ a := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · obtain rfl : n = 1 := by have := NeZero.pos n; omega
    exact exists_extension_one κ
  have hex : ∀ g ∈ (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker,
      Nonempty (I.StandardForm g) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact fun g hg ↦ (hasStableRangeLE_two_of_dimensionLEOne A).nonempty_standardForm_add_three hg
  exact ⟨_, hκ.standardFormValueHom hex (hκ.elementarySubgroup_le_conjStabilizer hn),
    fun a x hx ↦ standardFormValueHom_eq_of_coe_eq_leftCornerGL _ _ hex _ a (y := 0) x
      (hx.trans (leftCornerGL_zero _).symm)⟩

/-- The iterated extensions of `κ` to `GL_{n+k}(A, I)`. -/
private def extension (hκ : I.ExtensionConditions κ) : ∀ k,
    {ψ : (GeneralLinearGroup.map (n := Fin (n + k)) (Ideal.Quotient.mk I)).ker →* C //
      I.ExtensionConditions ψ}
  | 0 => ⟨κ, hκ⟩
  | k + 1 =>
    have h := (extension hκ k).property.exists_extension
    ⟨h.choose, h.choose_spec.1⟩

private theorem extension_succ_apply (hκ : I.ExtensionConditions κ) (k : ℕ)
    (x : (GeneralLinearGroup.map (n := Fin (n + k)) (Ideal.Quotient.mk I)).ker)
    (x' : (GeneralLinearGroup.map (n := Fin (n + (k + 1))) (Ideal.Quotient.mk I)).ker)
    (h : (x' : GL (Fin (n + (k + 1))) A) = stabilizeGL A (Nat.le_succ (n + k)) x) :
    (hκ.extension (k + 1)).val x' = (hκ.extension k).val x :=
  (hκ.extension k).property.exists_extension.choose_spec.2 x x' h

/-- **The homomorphism induced on relative `K₁`**: over a commutative ring whose nonzero primes are
maximal, a homomorphism `κ : GLₙ(A, I) → C`, `n ≥ 1`, that satisfies the conditions of Bass, Milnor
and Serre induces a homomorphism `K₁(A, I) → C`, whose value at the class of `x` is `κ x`
(`Ideal.ExtensionConditions.liftK1_mkGL`). -/
def liftK1 (hκ : I.ExtensionConditions κ) : idealAlgebraicK1 I.toTwoSided →* C :=
  liftGL (fun k ↦ (hκ.extension k).val) hκ.extension_succ_apply
    fun k ↦ (hκ.extension k).property.conj_elementary

/-- The homomorphism induced by `κ` on `K₁(A, I)` takes the value `κ x` at the class of `x`. -/
@[simp]
theorem liftK1_mkGL (hκ : I.ExtensionConditions κ)
    (x : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) :
    hκ.liftK1 (mkGL n I x) = κ x :=
  liftGL_mkGL (k := 0) _ _ _ x

/-- For `n ≥ 2`, the homomorphism induced by `κ` on `K₁(A, I)` is the only one whose composite with
the class map is `κ`. -/
theorem eq_liftK1 (hκ : I.ExtensionConditions κ) (hn : 2 ≤ n)
    {φ : idealAlgebraicK1 I.toTwoSided →* C} (hφ : ∀ x, φ (mkGL n I x) = κ x) :
    φ = hκ.liftK1 :=
  MonoidHom.ext fun y ↦ by
    obtain ⟨x, rfl⟩ := mkGL_surjective (hasStableRangeLE_two_of_dimensionLEOne A) hn y
    rw [hφ, liftK1_mkGL]

/-- A homomorphism on `GLₙ(A, I)`, `n ≥ 1`, that satisfies the conditions of Bass, Milnor and Serre
kills the matrices with trivial class in `K₁(A, I)`. -/
theorem ker_mkGL_le_ker (hκ : I.ExtensionConditions κ) :
    (mkGL n I).ker ≤ κ.ker := fun x hx ↦ by
  rw [MonoidHom.mem_ker, ← hκ.liftK1_mkGL, MonoidHom.mem_ker.1 hx, map_one]

end Ideal.ExtensionConditions
