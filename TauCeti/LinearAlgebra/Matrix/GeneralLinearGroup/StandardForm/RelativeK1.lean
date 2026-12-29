/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.Ideal.ClassMap
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.StandardForm.Extension.Conditions
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique

/-!
# Extending homomorphisms on `GLₙ(A, I)` to relative `K₁`

Let `A` be a commutative ring of Bass stable range at most two, `I` an ideal of `A` and `n ≥ 1`. Let
`κ : GLₙ(A, I) → C` be a homomorphism to a group that satisfies the conditions
`Ideal.ExtensionConditions` of Bass, Milnor and Serre. If `n ≥ 2`, assume that conjugation by
elementary matrices preserves the values `κ a * κ b` of the standard forms in `GL_{n+1}(A, I)`. This
always holds for `n ≥ 3`, and for `n = 2` if every nonzero prime ideal of `A` is maximal, for
example over a Dedekind domain. Then `κ` extends to `GL_{n+1}(A, I)`, and the extension satisfies
the same conditions. For `n ≥ 2` this is the extension step of Bass, Milnor and Serre. For `n = 1`
one such extension is `g ↦ κ (det g)`.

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

open Function Matrix TauCeti
open TauCeti.idealAlgebraicK1 (coe_det_mkGL liftGL liftGL_mkGL mkGL mkGL_surjective)

namespace Ideal.ExtensionConditions

variable {A : Type*} [CommRing A] {I : Ideal A} {n : ℕ} [NeZero n]
  {C : Type*} [Group C] {κ : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker →* C}

/-- **The extension step in rank one**: every homomorphism on `GL₁(A, I)` extends to `GL₂(A, I)`
through the determinant, and the extension satisfies the conditions of Bass, Milnor and Serre. -/
private theorem exists_extension_one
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
value `κ a * κ b` of a standard form `L(a, y) e_{n,0}(t) R(b, p)`. It satisfies the hypotheses of
the next extension step. -/
private def step (hA : HasStableRangeLE A 2) (hn : 2 ≤ n) (hκ : I.ExtensionConditions κ ∧
      elementarySubgroup (Fin (n + 1)) A ≤ conjStabilizer (I.standardFormValue κ)) :
    {ψ : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker →* C //
      I.ExtensionConditions ψ ∧
        elementarySubgroup (Fin (n + 1 + 1)) A ≤ conjStabilizer (I.standardFormValue ψ)} :=
  have hψ := hκ.1.standardFormValueHom (fun _ hg ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact hA.nonempty_standardForm_add_three hg) hκ.2
  ⟨_, hψ, hψ.elementarySubgroup_le_conjStabilizer_of_hasStableRangeLE hA (Nat.succ_le_succ hn)⟩

private theorem step_apply (hA : HasStableRangeLE A 2) (hn : 2 ≤ n)
    (hκ : I.ExtensionConditions κ ∧
      elementarySubgroup (Fin (n + 1)) A ≤ conjStabilizer (I.standardFormValue κ))
    (a : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker)
    (x : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker)
    (hx : (x : GL (Fin (n + 1)) A) = stabilizeGL A n.le_succ a) :
    (step hA hn hκ).val x = κ a :=
  standardFormValueHom_eq_of_coe_eq_leftCornerGL _ _ _ _ a (y := 0) x
    (hx.trans (leftCornerGL_zero _).symm)

/-- **The extension step**: over a commutative ring of stable range at most two, a homomorphism `κ`
on `GLₙ(A, I)`, `n ≥ 1`, that satisfies the conditions of Bass, Milnor and Serre extends along
stabilization to a homomorphism on `GL_{n+1}(A, I)` that satisfies them too, provided that for
`n ≥ 2` conjugation by elementary matrices preserves the values of the value function of `κ`. -/
theorem exists_extension (hκ : I.ExtensionConditions κ) (hA : HasStableRangeLE A 2)
    (hE : 2 ≤ n → elementarySubgroup (Fin (n + 1)) A ≤ conjStabilizer (I.standardFormValue κ)) :
    ∃ ψ : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker →* C,
      I.ExtensionConditions ψ ∧
        ∀ (a : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker)
          (x : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker),
          (x : GL (Fin (n + 1)) A) = stabilizeGL A n.le_succ a → ψ x = κ a := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · obtain rfl : n = 1 := by have := NeZero.pos n; omega
    exact exists_extension_one κ
  · exact ⟨_, (step hA hn ⟨hκ, hE hn⟩).property.1, step_apply hA hn ⟨hκ, hE hn⟩⟩

/-- The iterated extensions of `κ` to `GL_{n+k}(A, I)`, for `n ≥ 2`, with the hypotheses of the next
extension step. -/
private def extension (hA : HasStableRangeLE A 2) (hn : 2 ≤ n) (hκ : I.ExtensionConditions κ ∧
      elementarySubgroup (Fin (n + 1)) A ≤ conjStabilizer (I.standardFormValue κ)) : ∀ k,
    {ψ : (GeneralLinearGroup.map (n := Fin (n + k)) (Ideal.Quotient.mk I)).ker →* C //
      I.ExtensionConditions ψ ∧
        elementarySubgroup (Fin (n + k + 1)) A ≤ conjStabilizer (I.standardFormValue ψ)}
  | 0 => ⟨κ, hκ⟩
  | k + 1 => step (n := n + k) hA (Nat.le_add_right_of_le hn) (extension hA hn hκ k).property

-- The next two lemmas are the defining equations of `extension`; `n + 0` reduces to `n` and
-- `n + (k + 1)` to `(n + k) + 1`, so that both sides have the same type.
private theorem extension_zero_apply (hA : HasStableRangeLE A 2) (hn : 2 ≤ n)
    (hκ : I.ExtensionConditions κ ∧
      elementarySubgroup (Fin (n + 1)) A ≤ conjStabilizer (I.standardFormValue κ))
    (x : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) :
    (extension hA hn hκ 0).val x = κ x :=
  rfl

private theorem extension_succ (hA : HasStableRangeLE A 2) (hn : 2 ≤ n)
    (hκ : I.ExtensionConditions κ ∧
      elementarySubgroup (Fin (n + 1)) A ≤ conjStabilizer (I.standardFormValue κ)) (k : ℕ) :
    extension hA hn hκ (k + 1) =
      step hA (Nat.le_add_right_of_le hn) (extension hA hn hκ k).property :=
  rfl

private theorem extension_succ_apply (hA : HasStableRangeLE A 2) (hn : 2 ≤ n)
    (hκ : I.ExtensionConditions κ ∧
      elementarySubgroup (Fin (n + 1)) A ≤ conjStabilizer (I.standardFormValue κ)) (k : ℕ)
    (x : (GeneralLinearGroup.map (n := Fin (n + k)) (Ideal.Quotient.mk I)).ker)
    (x' : (GeneralLinearGroup.map (n := Fin (n + (k + 1))) (Ideal.Quotient.mk I)).ker)
    (h : (x' : GL (Fin (n + (k + 1))) A) = stabilizeGL A (Nat.le_succ (n + k)) x) :
    (extension hA hn hκ (k + 1)).val x' = (extension hA hn hκ k).val x := by
  rw [extension_succ]
  exact step_apply _ _ _ x x' h

section LiftK1

variable (hκ : I.ExtensionConditions κ) (hA : HasStableRangeLE A 2) (hn : 2 ≤ n)
  (hE : elementarySubgroup (Fin (n + 1)) A ≤ conjStabilizer (I.standardFormValue κ))

/-- **The homomorphism induced on relative `K₁`**: over a commutative ring of stable range at most
two, a homomorphism `κ : GLₙ(A, I) → C`, `n ≥ 2`, that satisfies the conditions of Bass, Milnor and
Serre induces a homomorphism `K₁(A, I) → C`, provided that conjugation by elementary matrices
preserves the values of the value function of `κ`. The proviso always holds for `n ≥ 3`
(`Ideal.ExtensionConditions.elementarySubgroup_le_conjStabilizer_of_hasStableRangeLE`), and for
`n = 2` over a ring whose nonzero primes are maximal
(`Ideal.ExtensionConditions.elementarySubgroup_le_conjStabilizer`).

The value at the class of `x` is `κ x` (`Ideal.ExtensionConditions.liftK1_mkGL`), and this is the
only such homomorphism (`Ideal.ExtensionConditions.eq_liftK1`); for `n = 1` there can be several. -/
def liftK1 : idealAlgebraicK1 I.toTwoSided →* C :=
  liftGL (fun k ↦ (extension hA hn ⟨hκ, hE⟩ k).val) (extension_succ_apply hA hn ⟨hκ, hE⟩)
    fun k ↦ (extension hA hn ⟨hκ, hE⟩ k).property.1.conj_elementary

/-- The homomorphism induced by `κ` on `K₁(A, I)` takes the value `κ x` at the class of `x`. -/
@[simp]
theorem liftK1_mkGL (x : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) :
    hκ.liftK1 hA hn hE (mkGL n I x) = κ x :=
  (liftGL_mkGL (k := 0) _ _ _ x).trans (extension_zero_apply hA hn ⟨hκ, hE⟩ x)

/-- **The compatible extensions of `κ` to all higher ranks**: the homomorphism that `κ` induces on
`GL_{n+k}(A, I)` through `K₁(A, I)` satisfies the conditions of Bass, Milnor and Serre. For `k = 0`
it is `κ` (`Ideal.ExtensionConditions.liftK1_mkGL`), and these homomorphisms are compatible with
stabilization (`TauCeti.idealAlgebraicK1.mkGL_eq_of_coe_eq_stabilizeGL`). -/
theorem extensionConditions_liftK1_comp_mkGL (k : ℕ) :
    I.ExtensionConditions ((hκ.liftK1 hA hn hE).comp (mkGL (n + k) I)) := by
  have h : (hκ.liftK1 hA hn hE).comp (mkGL (n + k) I) = (extension hA hn ⟨hκ, hE⟩ k).val :=
    MonoidHom.ext fun x ↦ liftGL_mkGL _ _ _ x
  exact h ▸ (extension hA hn ⟨hκ, hE⟩ k).property.1

/-- The homomorphism induced by `κ` on `K₁(A, I)` is the only one whose composite with the class map
is `κ`. -/
theorem eq_liftK1 {φ : idealAlgebraicK1 I.toTwoSided →* C} (hφ : ∀ x, φ (mkGL n I x) = κ x) :
    φ = hκ.liftK1 hA hn hE :=
  MonoidHom.ext fun y ↦ by
    obtain ⟨x, rfl⟩ := mkGL_surjective hA hn y
    rw [hφ, liftK1_mkGL]

end LiftK1

/-- Under the hypotheses of `Ideal.ExtensionConditions.exists_extension`, a homomorphism on
`GLₙ(A, I)`, `n ≥ 1`, that satisfies the conditions of Bass, Milnor and Serre kills the matrices
with trivial class in `K₁(A, I)`. -/
theorem ker_mkGL_le_ker (hκ : I.ExtensionConditions κ) (hA : HasStableRangeLE A 2)
    (hE : 2 ≤ n → elementarySubgroup (Fin (n + 1)) A ≤ conjStabilizer (I.standardFormValue κ)) :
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
  · rw [← hκ.liftK1_mkGL hA hn (hE hn), hx, map_one]

end Ideal.ExtensionConditions
