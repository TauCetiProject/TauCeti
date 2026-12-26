/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.GaloisSet.Wreath
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import Mathlib.Data.Finite.Perm

/-!
# Wood's fibre count for a transitive base

Fix a transitive Galois set, a point `a` and a relative Galois set on the fibre at `a`.
There are exactly `(m!)^(n - 1)` wreath Galois sets inducing these data
(`TauCeti.WreathGaloisSet.natCard_base_fiber`). This is the multiplicity of the relative
action in the transitive wreath mass.

Choose group elements `s i` carrying `a` to `i`, with `s a = 1`. The remaining choices are
the permutations of the labels given by transport along `s i` for `i ≠ a`. In these coordinates
the action of `g` from the fibre at `i` to that at `g • i` is the given relative action of
`(s (g • i))⁻¹ * g * s i`. This is the transversal word of the monomial construction
(`TauCeti.lWord`), here indexed by the given base labels instead of cosets.

## References

* M. M. Wood, *Mass formulas for local Galois representations to wreath products and cross
  products*, Algebra & Number Theory **2** (2008), 391–405, Lemma 2.2.
-/

noncomputable section

namespace TauCeti.WreathGaloisSet

open Equiv

universe u

variable {K : Type u} [Field K] {m n : ℕ} {τ : GaloisSet K n} {a : Fin n}
  {L : IntermediateField K (SeparableClosure K)}
  (hL : ∀ g, g ∈ L.fixingSubgroup ↔ τ.val g a = a)
  {s : Fin n → Gal(SeparableClosure K/K)} (hs : ∀ i, τ.val (s i) a = i)
  (χ : RelativeGaloisSet L m)

/-- The element acting on the reference fibre after moving the two endpoints back to it. -/
private def fiberWord (g : Gal(SeparableClosure K/K)) (i : Fin n) : L.fixingSubgroup :=
  ⟨(s (τ.val g i))⁻¹ * g * s i, (hL _).mpr (by simp [hs, Equiv.symm_apply_eq])⟩

private theorem fiberWord_mul (g h : Gal(SeparableClosure K/K)) (i : Fin n) :
    fiberWord hL hs (g * h) i = fiberWord hL hs g (τ.val h i) * fiberWord hL hs h i := by
  apply Subtype.ext
  simp [fiberWord, mul_assoc]

/-- The permutation representation in the fibre labellings `α`. -/
private def liftHom (α : Fin n → Perm (Fin m)) :
    Gal(SeparableClosure K/K) →* Perm (Fin n × Fin m) where
  toFun g := prodShear (τ.val g) fun i ↦
    α (τ.val g i) * χ.val (fiberWord hL hs g i) * (α i)⁻¹
  map_one' := by
    have hw (i : Fin n) : fiberWord hL hs 1 i = 1 := Subtype.ext (by simp [fiberWord])
    apply Equiv.ext
    intro x
    simp [hw]
  map_mul' g h := by
    apply Equiv.ext
    intro x
    simp [fiberWord_mul]

private theorem liftHom_apply (α : Fin n → Perm (Fin m)) (g : Gal(SeparableClosure K/K))
    (i : Fin n) (j : Fin m) :
    liftHom hL hs χ α g (i, j) =
      (τ.val g i, α (τ.val g i) (χ.val (fiberWord hL hs g i) ((α i)⁻¹ j))) := by
  simp [liftHom]

/-- An open normal subgroup inside the relative kernel acts trivially on every fibre. -/
private theorem isOpen_ker_liftHom [FiniteDimensional K L] (α : Fin n → Perm (Fin m)) :
    IsOpen ((liftHom hL hs χ α).ker : Set Gal(SeparableClosure K/K)) := by
  let U : OpenNormalSubgroup L.fixingSubgroup :=
    { toSubgroup := χ.val.ker, isOpen' := χ.property }
  obtain ⟨N, hN⟩ := OpenNormalSubgroup.exists_le_map_subtype L.fixingSubgroup_isOpen U
  refine Subgroup.isOpen_mono (H₁ := N.toSubgroup) (fun g hg ↦ ?_) N.isOpen
  rw [MonoidHom.mem_ker]
  apply Equiv.ext
  rintro ⟨i, j⟩
  obtain ⟨h, hh, he⟩ := Subgroup.mem_map.mp (hN (N.isNormal'.conj_mem' g hg (s i)))
  rw [Subgroup.subtype_apply] at he
  have hi : τ.val g i = i := by
    simpa [he, hs, Equiv.symm_apply_eq] using (hL h.val).mp h.property
  have hw : fiberWord hL hs g i = h := Subtype.ext (by simp [fiberWord, hi, he])
  have hk : χ.val h = 1 := MonoidHom.mem_ker.mp hh
  simp [liftHom_apply, hi, hw, hk]

variable [NeZero m]

/-- The lifts with a prescribed action of the stabilizer on the fibre over `a`. -/
private abbrev Lifts (τ : GaloisSet K n) (a : Fin n) (χ : RelativeGaloisSet L m) :=
  {ρ : WreathGaloisSet K m n // ρ.base = τ ∧
    ∀ (h : L.fixingSubgroup) (j : Fin m), ρ.val h.val (a, j) = (a, χ.val h j)}

/-- The label permutation on transport from the reference fibre along `g`. -/
private def transportLabels (ρ : WreathGaloisSet K m n) (a : Fin n)
    (g : Gal(SeparableClosure K/K)) : Perm (Fin m) :=
  Equiv.ofBijective (fun j ↦ (ρ.val g (a, j)).2) <| Finite.injective_iff_bijective.mp <| by
    intro j k hjk
    have h : ρ.val g (a, j) = ρ.val g (a, k) := Prod.ext (ρ.fst_val_apply_eq g rfl) hjk
    exact (Prod.mk.inj ((ρ.val g).injective h)).2

include hL hs in
/-- Transport along the chosen representatives determines the entire lift. -/
private theorem lifts_ext (ha : s a = 1) {ρ π : Lifts τ a χ}
    (he : ∀ i, i ≠ a → transportLabels ρ.val a (s i) = transportLabels π.val a (s i)) :
    ρ = π := by
  have htransport (i : Fin n) (j : Fin m) :
      ρ.val.val (s i) (a, j) = π.val.val (s i) (a, j) := by
    by_cases hi : i = a
    · simp [hi, ha]
    exact Prod.ext (by simp [ρ.property.1, π.property.1]) (Equiv.congr_fun (he i hi) j)
  refine Subtype.ext (WreathGaloisSet.ext fun g ⟨i, j⟩ ↦ ?_)
  -- Write the source point as transport from the reference fibre.
  obtain ⟨k, hk⟩ := (transportLabels ρ.val a (s i)).surjective j
  have hx : ρ.val.val (s i) (a, k) = (i, j) :=
    Prod.ext (by simp [ρ.property.1, hs]) hk
  have hg : g * s i = s (τ.val g i) * (fiberWord hL hs g i).val := by
    simp [fiberWord, mul_assoc]
  have act (σ : Lifts τ a χ) :
      σ.val.val g (σ.val.val (s i) (a, k)) =
        σ.val.val (s (τ.val g i)) (a, χ.val (fiberWord hL hs g i) k) := by
    rw [← Perm.mul_apply, ← map_mul, hg, map_mul, Perm.mul_apply, σ.property.2]
  rw [← hx, act ρ, htransport, ← act π, htransport]

include hL hs in
/-- Every assignment of label permutations away from the reference point occurs. -/
private theorem exists_lift [FiniteDimensional K L] (ha : s a = 1)
    (β : {i : Fin n // i ≠ a} → Perm (Fin m)) :
    ∃ ρ : Lifts τ a χ, ∀ i : {i : Fin n // i ≠ a},
      transportLabels ρ.val a (s i) = β i := by
  let α (i : Fin n) : Perm (Fin m) := if h : i = a then 1 else β ⟨i, h⟩
  let ρ : WreathGaloisSet K m n :=
    ⟨liftHom hL hs χ α, isOpen_ker_liftHom hL hs χ α, by
      rintro g ⟨i, j⟩ ⟨k, l⟩ h
      simp only [liftHom_apply] at h ⊢
      rw [h]⟩
  have hb : ρ.base = τ := by
    apply GaloisSet.ext
    intro g i
    simp [base_val_apply, ρ, liftHom_apply]
  have hf (h : L.fixingSubgroup) (j : Fin m) : ρ.val h.val (a, j) = (a, χ.val h j) := by
    have hh := (hL _).mp h.property
    have hw : fiberWord hL hs h.val a = h := Subtype.ext (by simp [fiberWord, hh, ha])
    simp [ρ, liftHom_apply, hw, hh, α]
  refine ⟨⟨ρ, hb, hf⟩, fun i ↦ Equiv.ext fun j ↦ ?_⟩
  have hw : fiberWord hL hs (s i) a = 1 := Subtype.ext (by simp [fiberWord, hs, ha])
  simp [transportLabels, ρ, liftHom_apply, hw, hs, α, i.property]

/-- **Wood's fibre count** (Lemma 2.2, transitive case). With the transitive base and
the action of its point stabilizer on one fibre prescribed, the wreath Galois sets number
`(m!)^(n - 1)`, one independent labelling for each of the other fibres. -/
public theorem natCard_base_fiber (τ : GaloisSet K n) (hτ : τ.IsTransitive) (a : Fin n)
    (χ : RelativeGaloisSet (letI := τ.mulAction
      IntermediateField.fixedField (MulAction.stabilizer Gal(SeparableClosure K/K) a)) m) :
    Nat.card {ρ : WreathGaloisSet K m n // ρ.base = τ ∧
      ∀ h j, ρ.val h.val (a, j) = (a, χ.val h j)} = m.factorial ^ (n - 1) := by
  let := τ.mulAction
  let L := IntermediateField.fixedField (MulAction.stabilizer Gal(SeparableClosure K/K) a)
  have hL : ∀ g, g ∈ L.fixingSubgroup ↔ τ.val g a = a := by
    intro g
    rw [τ.fixingSubgroup_fixedField_stabilizer, MulAction.mem_stabilizer_iff, τ.smul_def]
  have : FiniteDimensional K L := τ.finiteDimensional_fixedField_stabilizer a
  choose s hs using (τ.isTransitive_iff.mp hτ a)
  let t := Function.update s a 1
  have ha : t a = 1 := by simp [t]
  have ht (i : Fin n) : τ.val (t i) a = i := by
    by_cases hi : i = a
    · simp [hi, ha]
    simp [t, hi, hs]
  let F : Lifts τ a χ → {i : Fin n // i ≠ a} → Perm (Fin m) :=
    fun ρ i ↦ transportLabels ρ.val a (t i)
  have hF : Function.Bijective F := by
    constructor
    · intro ρ π he
      exact lifts_ext hL ht χ ha fun i hi ↦ congrFun he ⟨i, hi⟩
    · intro β
      obtain ⟨ρ, hρ⟩ := exists_lift hL ht χ ha β
      exact ⟨ρ, funext hρ⟩
  rw [Nat.card_eq_of_bijective F hF, Nat.card_fun, Nat.card_perm, Nat.card_fin]
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (· = a)]

end TauCeti.WreathGaloisSet
