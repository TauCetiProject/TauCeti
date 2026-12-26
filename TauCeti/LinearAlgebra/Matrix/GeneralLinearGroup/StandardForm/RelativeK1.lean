/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.Ideal.ClassMap
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.StandardForm.Extension.Conditions
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique
import TauCeti.RingTheory.StableRange.Commutative

/-!
# Extending homomorphisms on `GLₙ(A, I)` to relative `K₁`

Let `A` be a commutative ring in which every nonzero prime ideal is maximal, for example a Dedekind
domain, `I` an ideal of `A` and `n ≥ 1`. A homomorphism `κ : GLₙ(A, I) → C` to a group that
satisfies the conditions `Ideal.ExtensionConditions` of Bass, Milnor and Serre extends to
`GL_{n+1}(A, I)`, and the extension satisfies the same conditions. For `n ≥ 2` this is the extension
step of Bass, Milnor and Serre. For `n = 1` one such extension is `g ↦ κ (det g)`.

Let `n ≥ 2`. Iterating the extension step gives a family of homomorphisms on `GL_{n+k}(A, I)` for
all `k`, compatible with stabilization and invariant under conjugation by elementary matrices, and
so a homomorphism `K₁(A, I) → C`. Its composite with the class map `GLₙ(A, I) → K₁(A, I)` is `κ`,
and it is the only such homomorphism because the class map is surjective.

## Main definitions

* `Ideal.ExtensionConditions.liftK1`: the homomorphism `K₁(A, I) → C` induced by `κ`, for
  `n ≥ 2`.

## Main results

* `Ideal.ExtensionConditions.exists_extension`: `κ` extends to `GL_{n+1}(A, I)`, and the extension
  satisfies the conditions again.
* `Ideal.ExtensionConditions.liftK1_mkGL`: the value of the induced homomorphism at the class of
  `x ∈ GLₙ(A, I)` is `κ x`.
* `Ideal.ExtensionConditions.extensionConditions_liftK1_comp_mkGL`: the homomorphisms induced on
  `GL_{n+k}(A, I)`, for all `k`, satisfy the conditions.
* `Ideal.ExtensionConditions.eq_liftK1`: the induced homomorphism is unique.
* `Ideal.ExtensionConditions.ker_mkGL_le_ker`: `κ` kills the matrices with trivial class in
  `K₁(A, I)`.

## References

* H. Bass, J. Milnor, J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS **33** (1967), §§8–11.
-/

public section

noncomputable section

open Matrix TauCeti
open TauCeti.idealAlgebraicK1 (coe_det_mkGL liftGL liftGL_mkGL mkGL mkGL_surjective)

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
  have hmem (x : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
      (((GeneralLinearGroup.scalar (Fin 1)).comp GeneralLinearGroup.det).comp
        (Subgroup.subtype _)) x ∈
          (GeneralLinearGroup.map (n := Fin 1) (Ideal.Quotient.mk I)).ker := by
    simp [GeneralLinearGroup.map_scalar, ← GeneralLinearGroup.map_det,
      MonoidHom.mem_ker.1 x.property]
  let δ := MonoidHom.codRestrict _ _ hmem
  have hδ {x x' : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker}
      (h : GeneralLinearGroup.det (x : GL (Fin 2) A) = GeneralLinearGroup.det (x' : GL (Fin 2) A)) :
      κ.comp δ x = κ.comp δ x' :=
    congrArg κ (Subtype.ext (by simp [δ, h]))
  exact ⟨κ.comp δ, ⟨fun t _ x x' h ↦ hδ (Units.ext h.det_eq), fun e _ x x' h ↦ hδ (by simp [h]),
    fun d x x' h ↦ hδ (by simp [h, mul_right_comm]), fun x hx ↦ (hδ (by simp)).trans hx⟩,
    fun a x hx ↦ congrArg κ (Subtype.ext (by simp [δ, hx, ← GeneralLinearGroup.eq_scalar_det]))⟩

/-- **The extension step in rank at least two**: the homomorphism on `GL_{n+1}(A, I)` given by the
value `κ a * κ b` of a standard form `L(a, y) e_{n,0}(t) R(b, p)`. -/
private def step (hκ : I.ExtensionConditions κ) (hn : 2 ≤ n) :
    {ψ : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker →* C //
      I.ExtensionConditions ψ} :=
  ⟨_, hκ.standardFormValueHom (fun _ hg ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact (hasStableRangeLE_two_of_dimensionLEOne A).nonempty_standardForm_add_three hg)
    (hκ.elementarySubgroup_le_conjStabilizer hn)⟩

private theorem step_apply (hκ : I.ExtensionConditions κ) (hn : 2 ≤ n)
    (a : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker)
    (x : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker)
    (hx : (x : GL (Fin (n + 1)) A) = stabilizeGL A n.le_succ a) : (hκ.step hn).val x = κ a :=
  standardFormValueHom_eq_of_coe_eq_leftCornerGL _ _ _ _ a (y := 0) x
    (hx.trans (leftCornerGL_zero _).symm)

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
  · exact ⟨_, (hκ.step hn).property, hκ.step_apply hn⟩

/-- The iterated extensions of `κ` to `GL_{n+k}(A, I)`, for `n ≥ 2`. -/
private def extension (hκ : I.ExtensionConditions κ) (hn : 2 ≤ n) : ∀ k,
    {ψ : (GeneralLinearGroup.map (n := Fin (n + k)) (Ideal.Quotient.mk I)).ker →* C //
      I.ExtensionConditions ψ}
  | 0 => ⟨κ, hκ⟩
  | k + 1 => (extension hκ hn k).property.step (Nat.le_add_right_of_le hn)

-- The next two lemmas are the defining equations of `extension`; `n + 0` reduces to `n` and
-- `n + (k + 1)` to `(n + k) + 1`, so that both sides have the same type.
private theorem extension_zero_apply (hκ : I.ExtensionConditions κ) (hn : 2 ≤ n)
    (x : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) :
    (hκ.extension hn 0).val x = κ x :=
  rfl

private theorem extension_succ (hκ : I.ExtensionConditions κ) (hn : 2 ≤ n) (k : ℕ) :
    hκ.extension hn (k + 1) =
      (hκ.extension hn k).property.step (Nat.le_add_right_of_le hn) :=
  rfl

private theorem extension_succ_apply (hκ : I.ExtensionConditions κ) (hn : 2 ≤ n) (k : ℕ)
    (x : (GeneralLinearGroup.map (n := Fin (n + k)) (Ideal.Quotient.mk I)).ker)
    (x' : (GeneralLinearGroup.map (n := Fin (n + (k + 1))) (Ideal.Quotient.mk I)).ker)
    (h : (x' : GL (Fin (n + (k + 1))) A) = stabilizeGL A (Nat.le_succ (n + k)) x) :
    (hκ.extension hn (k + 1)).val x' = (hκ.extension hn k).val x := by
  rw [extension_succ]
  exact step_apply _ _ x x' h

/-- **The homomorphism induced on relative `K₁`**: over a commutative ring whose nonzero primes are
maximal, a homomorphism `κ : GLₙ(A, I) → C`, `n ≥ 2`, that satisfies the conditions of Bass, Milnor
and Serre induces a homomorphism `K₁(A, I) → C`, whose value at the class of `x` is `κ x`
(`Ideal.ExtensionConditions.liftK1_mkGL`). It is the only such homomorphism
(`Ideal.ExtensionConditions.eq_liftK1`); for `n = 1` there can be several. -/
def liftK1 (hκ : I.ExtensionConditions κ) (hn : 2 ≤ n) : idealAlgebraicK1 I.toTwoSided →* C :=
  liftGL (fun k ↦ (hκ.extension hn k).val) (hκ.extension_succ_apply hn)
    fun k ↦ (hκ.extension hn k).property.conj_elementary

/-- The homomorphism induced by `κ` on `K₁(A, I)` takes the value `κ x` at the class of `x`. -/
@[simp]
theorem liftK1_mkGL (hκ : I.ExtensionConditions κ) (hn : 2 ≤ n)
    (x : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) :
    hκ.liftK1 hn (mkGL n I x) = κ x :=
  (liftGL_mkGL (k := 0) _ _ _ x).trans (hκ.extension_zero_apply hn x)

/-- **The compatible extensions of `κ` to all higher ranks**: the homomorphism that `κ` induces on
`GL_{n+k}(A, I)` through `K₁(A, I)` satisfies the conditions of Bass, Milnor and Serre. For `k = 0`
it is `κ` (`Ideal.ExtensionConditions.liftK1_mkGL`), and these homomorphisms are compatible with
stabilization (`TauCeti.idealAlgebraicK1.mkGL_eq_of_coe_eq_stabilizeGL`). -/
theorem extensionConditions_liftK1_comp_mkGL (hκ : I.ExtensionConditions κ) (hn : 2 ≤ n) (k : ℕ) :
    I.ExtensionConditions ((hκ.liftK1 hn).comp (mkGL (n + k) I)) := by
  have h : (hκ.liftK1 hn).comp (mkGL (n + k) I) = (hκ.extension hn k).val :=
    MonoidHom.ext fun x ↦ liftGL_mkGL _ _ _ x
  exact h ▸ (hκ.extension hn k).property

/-- The homomorphism induced by `κ` on `K₁(A, I)` is the only one whose composite with the class map
is `κ`. -/
theorem eq_liftK1 (hκ : I.ExtensionConditions κ) (hn : 2 ≤ n)
    {φ : idealAlgebraicK1 I.toTwoSided →* C} (hφ : ∀ x, φ (mkGL n I x) = κ x) :
    φ = hκ.liftK1 hn :=
  MonoidHom.ext fun y ↦ by
    obtain ⟨x, rfl⟩ := mkGL_surjective (hasStableRangeLE_two_of_dimensionLEOne A) hn y
    rw [hφ, liftK1_mkGL]

/-- A homomorphism on `GLₙ(A, I)`, `n ≥ 1`, that satisfies the conditions of Bass, Milnor and Serre
kills the matrices with trivial class in `K₁(A, I)`. -/
theorem ker_mkGL_le_ker (hκ : I.ExtensionConditions κ) :
    (mkGL n I).ker ≤ κ.ker := fun x hx ↦ by
  rw [MonoidHom.mem_ker] at hx ⊢
  rcases Nat.lt_or_ge n 2 with hn | hn
  · -- a `1 × 1` matrix is determined by its determinant, and so by its class
    obtain rfl : n = 1 := by have := NeZero.pos n; omega
    have hdet : GeneralLinearGroup.det (x : GL (Fin 1) A) = 1 := by
      rw [← coe_det_mkGL, hx, map_one, OneMemClass.coe_one]
    rw [show x = 1 from Subtype.ext (by
      rw [GeneralLinearGroup.eq_scalar_det (x : GL (Fin 1) A), hdet, map_one,
        OneMemClass.coe_one]), map_one]
  · rw [← hκ.liftK1_mkGL hn, hx, map_one]

end Ideal.ExtensionConditions
