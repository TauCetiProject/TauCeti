/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.NumberTheory.ThetaLift.SharpData.Matrix
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# The finite block datum of a descent pair

Over a product of the chosen and twist residue rings, fix the inclusion matrix at the
chosen places. At the twist places allow an invertible top block and an arbitrary lower
block, weighting by the character of the top block. This datum is sharp for the level
that reduces to the identity at the chosen places. Its squared norm for counting
measure counts exactly the possible top and lower blocks at the twist places.

The normalization is that of `New.DescentPair.blockFn_normSq` and
`New.DescentPair.blockMass` in [grh-lean, `New/Determinant/Norms/AdjointThetaLift.lean`][source].

[source]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Norms/AdjointThetaLift.lean
-/

public section

open Matrix

namespace TauCeti.ThetaLift

variable {R S r t : Type*} [CommRing R] [CommRing S] [Fintype r] [Fintype t] [DecidableEq r]

/-- The block datum on the product of the chosen residue ring `R` and the twist residue ring `S`.
It is zero unless the `R`-component is the inclusion and the top block of the `S`-component
is invertible; there it takes the character of that invertible block. -/
noncomputable def descentBlockFn (χ : GL r S →* ℂˣ) (x : Matrix (r ⊕ t) r (R × S)) : ℂ := by
  classical
  exact if (x.map (RingHom.fst R S)).toRows₂ = 0 then
    sharpMatrixFn (GeneralLinearGroup.map (RingHom.fst R S)).ker
      (χ.comp (GeneralLinearGroup.map (RingHom.snd R S))) (fromCols 1 0) x
  else 0

open Classical in
private theorem descentBlockFn_eq (χ : GL r S →* ℂˣ) (x : Matrix (r ⊕ t) r (R × S)) :
    descentBlockFn χ x = if (x.map (RingHom.fst R S)).toRows₂ = 0 then
      sharpMatrixFn (GeneralLinearGroup.map (RingHom.fst R S)).ker
        (χ.comp (GeneralLinearGroup.map (RingHom.snd R S))) (fromCols 1 0) x else 0 := by
  classical
  rfl

/-- The block datum evaluated at a matrix with the required chosen component and a given
invertible twist top block. -/
theorem descentBlockFn_apply_of_top_eq (χ : GL r S →* ℂˣ)
    (x : Matrix (r ⊕ t) r (R × S)) (g : GL r S)
    (hR : x.map (RingHom.fst R S) = fromRows 1 0)
    (hS : (x.map (RingHom.snd R S)).toRows₁ = (g : Matrix r r S)) :
    descentBlockFn χ x = (χ g : ℂ) := by
  classical
  let k := (GeneralLinearGroup.prodEquiv r R S).symm (1, g)
  have hk : GeneralLinearGroup.prodEquiv r R S k = (1, g) := MulEquiv.apply_symm_apply _ _
  have hk₁ : GeneralLinearGroup.map (RingHom.fst R S) k = 1 := congrArg Prod.fst hk
  have hk₂ : GeneralLinearGroup.map (RingHom.snd R S) k = g := congrArg Prod.snd hk
  have hdecode : fromCols 1 0 * x = (k : Matrix r r (R × S)) := by
    rw [← fromRows_toRows x, fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero]
    apply (Matrix.prodEquiv r r R S).injective
    have ht : (x.map (RingHom.fst R S)).toRows₁ = 1 := by rw [hR, toRows₁_fromRows]
    exact Prod.ext (by simpa [toRows₁, Matrix.map] using ht.trans (congrArg Units.val hk₁).symm)
      (by simpa [toRows₁, Matrix.map] using hS.trans (congrArg Units.val hk₂).symm)
  rw [descentBlockFn_eq, hR, toRows₂_fromRows, ite_eq_left rfl,
    sharpMatrixFn_apply_of_mul_eq _ _ _ _ k hdecode]
  simp [hk₁, hk₂]

/-- The support consists exactly of the matrices with chosen component equal to the inclusion
and invertible twist top block. -/
@[simp] theorem descentBlockFn_ne_zero_iff (χ : GL r S →* ℂˣ)
    (x : Matrix (r ⊕ t) r (R × S)) :
    descentBlockFn χ x ≠ 0 ↔
      x.map (RingHom.fst R S) = fromRows 1 0 ∧ IsUnit (x.map (RingHom.snd R S)).toRows₁ := by
  classical
  constructor
  · intro hx
    have hlo : (x.map (RingHom.fst R S)).toRows₂ = 0 := by
      by_contra hn
      exact hx (by rw [descentBlockFn_eq, ite_eq_right hn])
    rw [descentBlockFn_eq, ite_eq_left hlo] at hx
    obtain ⟨g, hg, htop⟩ := (sharpMatrixFn_ne_zero_iff _ _ _ _).mp hx
    rw [← fromRows_toRows x, fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul,
      add_zero] at htop
    have hR : (x.map (RingHom.fst R S)).toRows₁ = 1 := by
      simpa [toRows₁, Matrix.map, GeneralLinearGroup.map_apply] using
        (congrArg (Matrix.map · (RingHom.fst R S)) htop).trans
          (congrArg Units.val (MonoidHom.mem_ker.mp hg))
    have hS : (x.map (RingHom.snd R S)).toRows₁ =
        (GeneralLinearGroup.map (RingHom.snd R S) g : Matrix r r S) := by
      simpa [toRows₁, Matrix.map, GeneralLinearGroup.map_apply] using
        congrArg (Matrix.map · (RingHom.snd R S)) htop
    exact ⟨by rw [← fromRows_toRows (x.map (RingHom.fst R S)), hR, hlo], hS.symm ▸ Units.isUnit _⟩
  · rintro ⟨hR, ⟨g, hg⟩⟩
    rw [descentBlockFn_apply_of_top_eq χ x g hR hg.symm]
    exact Units.ne_zero _

/-- The descent block datum is sharp for the level that is principal at the chosen places
and unrestricted at the twist places. The decoder takes the top block. -/
theorem isSharpMatrixFn_descentBlockFn (χ : GL r S →* ℂˣ) :
    IsSharpMatrixFn (GeneralLinearGroup.map (RingHom.fst R S)).ker
      (χ.comp (GeneralLinearGroup.map (RingHom.snd R S))) (fromCols 1 0 : Matrix r (r ⊕ t) (R × S))
      (descentBlockFn χ) := by
  classical
  rw [isSharpMatrixFn_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro he
    have hx := (descentBlockFn_ne_zero_iff χ (fromRows 1 0 : Matrix (r ⊕ t) r (R × S))).2 (by
      simp only [fromRows_map, toRows₁_fromRows,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _),
        true_and, isUnit_one])
    exact hx (congrFun he _)
  · intro g hg x
    have h : (x * (g : Matrix r r (R × S))).map (RingHom.fst R S) =
        x.map (RingHom.fst R S) := by
      rw [Matrix.map_mul]
      have hg' := congrArg Units.val (MonoidHom.mem_ker.mp hg)
      simpa [GeneralLinearGroup.map_apply] using congrArg
        ((x.map (RingHom.fst R S)) * ·) hg'
    rw [descentBlockFn_eq, descentBlockFn_eq, h]
    split_ifs
    · exact sharpMatrixFn_apply_mul _ _ _ g hg x
    · simp
  · intro x hx
    rw [descentBlockFn_eq] at hx
    split_ifs at hx
    · exact (sharpMatrixFn_ne_zero_iff _ _ _ _).mp hx
    · exact (hx rfl).elim

section Finite

variable [Fintype R] [Fintype S]

open Classical in
/-- For counting measure, the squared norm is the number of choices of an invertible top
block and an arbitrary lower block at the twist places; the chosen component contributes
only one matrix. -/
theorem sum_norm_sq_descentBlockFn (χ : GL r S →* ℂˣ) :
    ∑ x : Matrix (r ⊕ t) r (R × S), ‖descentBlockFn χ x‖ ^ 2 =
      (Nat.card (GL r S) : ℝ) * (Nat.card S : ℝ) ^ (Fintype.card t * Fintype.card r) := by
  classical
  let E := Matrix.prodEquiv (r ⊕ t) r R S
  let e : GL r S × Matrix t r S → Matrix (r ⊕ t) r (R × S) := fun (g, z) ↦
    E.symm (fromRows 1 0, fromRows (g : Matrix r r S) z)
  have he : Function.Injective e := by
    rintro ⟨g, z⟩ ⟨g', z'⟩ h
    have hrows := congrArg (fun x ↦ (E x).2) h
    simp only [e, Equiv.apply_symm_apply] at hrows
    exact Prod.ext (Units.ext (by simpa using congrArg Matrix.toRows₁ hrows))
      (by simpa using congrArg Matrix.toRows₂ hrows)
  have hval (p : GL r S × Matrix t r S) : descentBlockFn χ (e p) = (χ p.1 : ℂ) := by
    have hp : E (e p) = (fromRows 1 0, fromRows (p.1 : Matrix r r S) p.2) :=
      E.apply_symm_apply _
    exact descentBlockFn_apply_of_top_eq χ (e p) p.1
      (congrArg Prod.fst hp) (by simpa [E] using congrArg (fun q ↦ q.2.toRows₁) hp)
  have hsupp (x : Matrix (r ⊕ t) r (R × S)) (hx : x ∉ Set.range e) : descentBlockFn χ x = 0 := by
    by_contra hn
    obtain ⟨hR, ⟨g, hg⟩⟩ := (descentBlockFn_ne_zero_iff χ x).1 hn
    refine hx ⟨(g, (x.map (RingHom.snd R S)).toRows₂), E.injective ?_⟩
    have heq : E (e (g, (x.map (RingHom.snd R S)).toRows₂)) =
        (fromRows 1 0, fromRows (g : Matrix r r S) (x.map (RingHom.snd R S)).toRows₂) :=
      E.apply_symm_apply _
    rw [heq, hg, fromRows_toRows]
    exact Prod.ext hR.symm rfl
  have hsum : (∑ p : GL r S × Matrix t r S, ‖descentBlockFn χ (e p)‖ ^ 2) =
      ∑ x : Matrix (r ⊕ t) r (R × S), ‖descentBlockFn χ x‖ ^ 2 :=
    Fintype.sum_of_injective e he _ _ (fun x hx ↦ by simp [hsupp x hx]) (fun _ ↦ rfl)
  rw [← hsum]
  have hnorm (g : GL r S) : ‖(χ g : ℂ)‖ = 1 := by
    let f := (Units.coeHom ℂ).comp χ
    have hp : f g ^ Nat.card (GL r S) = 1 := by
      rw [← map_pow, pow_card_eq_one', map_one]
    exact Complex.norm_eq_one_of_pow_eq_one hp (Nat.card_pos (α := GL r S)).ne'
  have hcard : (Fintype.card (Matrix t r S) : ℝ) =
      (Nat.card S : ℝ) ^ (Fintype.card t * Fintype.card r) := by
    rw [← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_eq_fintype_card (α := t),
      Nat.card_eq_fintype_card (α := r), Nat.cast_pow, mul_comm (Fintype.card r)]
  simp only [hval, hnorm, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_prod, Nat.cast_mul]
  rw [← Nat.card_eq_fintype_card (α := GL r S), hcard]

end Finite

end TauCeti.ThetaLift
