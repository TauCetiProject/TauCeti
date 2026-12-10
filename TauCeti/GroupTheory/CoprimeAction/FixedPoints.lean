/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Solvable
public import TauCeti.Algebra.Group.Conj
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.GroupTheory.Complement.Conjugacy
import TauCeti.GroupTheory.Complement.Supplement
import TauCeti.GroupTheory.SemidirectProduct
import TauCeti.GroupTheory.SemidirectProduct.Action

/-!
# Fixed points of coprime actions

Let a group `S` act by automorphisms on a group `X` through `φ : S →* MulAut X`, with
`Nat.card S` and `Nat.card X` coprime (so both groups are finite unless one of them is trivial)
and `S` or `X` solvable, and let `X ⋊[φ] S` act on a set `Ω`.
**Glauberman's lemma** says that if the `X`-orbit of a point is `S`-invariant, it contains an
`S`-fixed point, and that the `S`-fixed points of an `X`-orbit form a single orbit of the
fixed-point subgroup `C_X(S)`. Writing the actions of `X` and `S` through `SemidirectProduct.inl`
and `SemidirectProduct.inr` encodes the compatibility `s • (x • ω) = (φ s x) • (s • ω)` of the two
actions.

The proof works in `G = X ⋊ S`, where `X` is a normal subgroup of order coprime to its index with
complement `S`. If the `X`-orbit of `ω` is `S`-invariant, the stabilizer of `ω` supplements `X`,
so it contains a complement of `X`, which is conjugate to `S` by the conjugacy of coprime
complements. If `S` fixes `ω` and `x • ω`, then `S` and its conjugate by `x⁻¹` are complements of
`X` inside the stabilizer of `ω`, hence conjugate by an element `y` of `X` fixing `ω`; then `x y`
normalizes `S`, which for an element of `X` means that it is fixed by `S`.

Applied to `Γ ⋊ S` acting on `Γ`, with `Γ` acting by conjugation, this compares the conjugacy
classes of `Γ` with those of `C = C_Γ(S)`: two elements of `C` conjugate in `Γ` are conjugate in
`C`, and every `S`-invariant class of `Γ` meets `C`, so that `t ↦` (the class of `t` in `Γ`) is a
bijection from the classes of `C` onto the `S`-invariant classes of `Γ`. Applied to the action of
`Γ ⋊ S` on subsets of `Γ` by left translation and through `S`, it shows that an `S`-invariant left
coset `g H` of an `S`-invariant subgroup `H` meets `C`; passing to the largest `S`-invariant
subgroup of `H`, so does every coset `g H` of any subgroup `H` with `s • g ∈ g H` for all `s`.
These counts are what compare the `S`-invariant characters of `Γ` with the characters of `C`.

## Main results

* `TauCeti.exists_forall_inr_smul_inl_smul_eq_of_coprime`: an `S`-invariant `X`-orbit contains an
  `S`-fixed point.
* `TauCeti.exists_forall_apply_eq_and_inl_smul_eq_of_coprime`: the `S`-fixed points of an
  `X`-orbit form one orbit of `C_X(S)`.
* `TauCeti.isConj_coe_fixedPoints_subgroup_iff_of_coprime`: two elements of `C_Γ(S)` conjugate in
  `Γ` are conjugate in `C_Γ(S)`.
* `TauCeti.exists_mem_fixedPoints_subgroup_isConj_of_coprime`: an `S`-invariant conjugacy class
  of `Γ` meets `C_Γ(S)`.
* `TauCeti.exists_mem_fixedPoints_subgroup_inv_mul_mem_of_coprime`: a left coset `g H` of a
  subgroup with `s • g ∈ g H` for all `s` (for `S`-invariant `H`, an `S`-invariant coset) meets
  `C_Γ(S)`.
* `TauCeti.bijOn_conjClasses_map_subtype_fixedPoints_subgroup_of_coprime` and
  `TauCeti.natCard_conjClasses_fixedPoints_subgroup_eq_natCard_invariant_conjClasses_of_coprime`:
  the conjugacy classes of `C_Γ(S)` correspond to the `S`-invariant conjugacy classes of `Γ`.

## References

* G. Glauberman, *Correspondences of characters for relatively prime operator groups*, Canad. J.
  Math. **20** (1968), 1465–1488, Lemma 3.
* I. M. Isaacs, *Character Theory of Finite Groups* (1976), Chapter 13, Glauberman's lemma.
* I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics 92, American Mathematical
  Society, 2008, Chapter 3.
-/

public section

open scoped Pointwise

open SemidirectProduct MulAction

namespace TauCeti

section Glauberman

variable {S X Ω : Type*} [Group S] [Group X] {φ : S →* MulAut X} [MulAction (X ⋊[φ] S) Ω]

/-- **Glauberman's lemma, existence of fixed points.** Let a group `S` act on a group `X` of
coprime order, with `S` or `X` solvable, and let `X ⋊ S` act on `Ω`. If the `X`-orbit of `ω`
is `S`-invariant, it contains a point fixed by `S`. -/
theorem exists_forall_inr_smul_inl_smul_eq_of_coprime
    (hcop : Nat.Coprime (Nat.card S) (Nat.card X))
    (hsolv : Group.IsSolvable S ∨ Group.IsSolvable X) {ω : Ω}
    (hω : ∀ s : S, ∃ x : X, (inr s : X ⋊[φ] S) • ω = (inl x : X ⋊[φ] S) • ω) :
    ∃ x : X, ∀ s : S,
      (inr s : X ⋊[φ] S) • (inl x : X ⋊[φ] S) • ω = (inl x : X ⋊[φ] S) • ω := by
  have hcop' := coprime_card_index_ker_rightHom (φ := φ) hcop
  -- The stabilizer of `ω` supplements the image of `X`.
  have hsup : (rightHom : X ⋊[φ] S →* S).ker ⊔ stabilizer _ ω = ⊤ := by
    refine eq_top_iff.2 fun g _ => ?_
    obtain ⟨x, hx⟩ := hω g.right
    have hg : g = inl (g.left * x) * ((inl x)⁻¹ * inr g.right) := by
      rw [map_mul, mul_assoc, mul_inv_cancel_left, inl_left_mul_inr_right]
    rw [hg]
    refine Subgroup.mul_mem_sup (by simp) ?_
    rw [mem_stabilizer_iff, mul_smul, hx, inv_smul_smul]
  obtain ⟨K, hKM, hK⟩ := Subgroup.exists_isComplement'_le_of_sup_eq_top hcop' hsup
  -- That complement is a conjugate of the image of `S` by an element of the image of `X`.
  obtain ⟨n, ⟨hn, -⟩, rfl⟩ := isComplement'_ker_rightHom_range_inr.exists_mem_inf_conj_smul_eq_of_le
    (hsolv.symm.imp (fun (_ : Group.IsSolvable X) => inferInstance)
      fun (_ : Group.IsSolvable S) => inferInstance)
    hcop' hK le_top le_top
  rw [← range_inl_eq_ker_rightHom] at hn
  obtain ⟨z, rfl⟩ := hn
  refine ⟨z⁻¹, fun s => ?_⟩
  have hfix : (inl z * inr s * (inl z)⁻¹) • ω = ω := hKM <| by
    rw [mem_conj_smul]
    simp [mul_assoc]
  simpa [mul_smul] using congrArg ((inl z : X ⋊[φ] S)⁻¹ • ·) hfix

/-- **Glauberman's lemma, fixed points form one orbit.** Let a group `S` act on a group `X` of
coprime order, with `S` or `X` solvable, and let `X ⋊ S` act on `Ω`. If `S` fixes `ω` and
`x • ω`, then `x • ω = c • ω` for some `c ∈ X` fixed by `S`. -/
theorem exists_forall_apply_eq_and_inl_smul_eq_of_coprime
    (hcop : Nat.Coprime (Nat.card S) (Nat.card X))
    (hsolv : Group.IsSolvable S ∨ Group.IsSolvable X) {ω : Ω}
    (hω : ∀ s : S, (inr s : X ⋊[φ] S) • ω = ω) {x : X}
    (hx : ∀ s : S,
      (inr s : X ⋊[φ] S) • (inl x : X ⋊[φ] S) • ω = (inl x : X ⋊[φ] S) • ω) :
    ∃ c : X, (∀ s : S, φ s c = c) ∧ (inl c : X ⋊[φ] S) • ω = (inl x : X ⋊[φ] S) • ω := by
  have hQ := isComplement'_ker_rightHom_range_inr (φ := φ)
  -- The image of `S` and its conjugate by `(inl x)⁻¹` are complements inside the stabilizer.
  have hQM : (inr : S →* X ⋊[φ] S).range ≤ stabilizer _ ω := by
    rintro _ ⟨s, rfl⟩
    exact hω s
  have hQ'M : MulAut.conj (inl x : X ⋊[φ] S)⁻¹ • (inr : S →* X ⋊[φ] S).range ≤
      stabilizer _ ω := by
    intro g hg
    rw [mem_conj_smul, inv_inv] at hg
    obtain ⟨s, hs⟩ := hg
    have hg : g = (inl x)⁻¹ * inr s * inl x := by
      rw [hs]
      group
    rw [mem_stabilizer_iff, hg, mul_smul, mul_smul, hx s, inv_smul_smul]
  obtain ⟨n, ⟨hn, hnM⟩, hconj⟩ := hQ.exists_mem_inf_conj_smul_eq_of_le
    (hsolv.symm.imp (fun (_ : Group.IsSolvable X) => inferInstance)
      fun (_ : Group.IsSolvable S) => inferInstance)
    (coprime_card_index_ker_rightHom hcop) (hQ.conj_smul _) hQM hQ'M
  rw [← range_inl_eq_ker_rightHom] at hn
  obtain ⟨y, rfl⟩ := hn
  -- Then `inl (x * y)` normalizes the image of `S`.
  have hnorm : MulAut.conj (inl (x * y) : X ⋊[φ] S) • (inr : S →* X ⋊[φ] S).range =
      (inr : S →* X ⋊[φ] S).range := by
    rw [map_mul, map_mul, mul_smul, hconj]
    simp
  refine ⟨x * y, conj_smul_range_inr_eq_iff.1 hnorm, ?_⟩
  rw [map_mul, mul_smul, hnM]

end Glauberman

section FixedPointSubgroup

variable {S Γ : Type*} [Group S] [Group Γ] [MulDistribMulAction S Γ]

section Conjugation

/-- `Γ ⋊ S` acts on `Γ` by automorphisms, `Γ` by conjugation and `S` through its action. -/
private def conjMulAut : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S →* MulAut Γ :=
  lift MulAut.conj (MulDistribMulAction.toMulAut S Γ) fun s => by
    ext x y
    simp [smul_mul', smul_inv']

/-- The action of `Γ ⋊ S` on `Γ` through `conjMulAut`. -/
private abbrev conjAction : MulAction (Γ ⋊[MulDistribMulAction.toMulAut S Γ] S) Γ :=
  MulAction.compHom Γ conjMulAut

attribute [local instance] conjAction

private theorem inl_smul_eq_conj (x y : Γ) :
    (inl x : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S) • y = x * y * x⁻¹ := by
  simp [MulAction.compHom_smul_def, conjMulAut]

private theorem inr_smul_eq_smul (s : S) (y : Γ) :
    (inr s : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S) • y = s • y := by
  simp [MulAction.compHom_smul_def, conjMulAut]

private theorem inr_smul_coe_fixedPoints (t : FixedPoints.subgroup S Γ) (s : S) :
    (inr s : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S) • (t : Γ) = t := by
  rw [inr_smul_eq_smul]
  exact (FixedPoints.mem_subgroup S Γ _).1 t.property s

/-- **Elements of `C_Γ(S)` conjugate in `Γ` are conjugate in `C_Γ(S)`**, for an action of `S` on `Γ`
of coprime order with `S` or `Γ` solvable. -/
theorem isConj_coe_fixedPoints_subgroup_iff_of_coprime
    (hcop : Nat.Coprime (Nat.card S) (Nat.card Γ))
    (hsolv : Group.IsSolvable S ∨ Group.IsSolvable Γ) {t t' : FixedPoints.subgroup S Γ} :
    IsConj (t : Γ) t' ↔ IsConj t t' := by
  refine ⟨fun h => ?_, (FixedPoints.subgroup S Γ).subtype.map_isConj⟩
  obtain ⟨x, hx⟩ := isConj_iff.1 h
  obtain ⟨c, hc, hct⟩ := exists_forall_apply_eq_and_inl_smul_eq_of_coprime hcop hsolv
    (inr_smul_coe_fixedPoints t) (x := x)
    (fun s => by rw [inl_smul_eq_conj, hx, inr_smul_coe_fixedPoints])
  refine isConj_iff.2 ⟨⟨c, (FixedPoints.mem_subgroup S Γ c).2 hc⟩, Subtype.ext ?_⟩
  rw [inl_smul_eq_conj, inl_smul_eq_conj, hx] at hct
  simpa using hct

/-- **An `S`-invariant conjugacy class of `Γ` meets `C_Γ(S)`**, for an action of `S` on `Γ` of
coprime order with `S` or `Γ` solvable: if `s • g` is conjugate to `g` for every `s`, then `g` is
conjugate to an element fixed by `S`. -/
theorem exists_mem_fixedPoints_subgroup_isConj_of_coprime
    (hcop : Nat.Coprime (Nat.card S) (Nat.card Γ))
    (hsolv : Group.IsSolvable S ∨ Group.IsSolvable Γ) {g : Γ} (hg : ∀ s : S, IsConj (s • g) g) :
    ∃ t ∈ FixedPoints.subgroup S Γ, IsConj t g := by
  obtain ⟨x, hx⟩ := exists_forall_inr_smul_inl_smul_eq_of_coprime hcop hsolv (ω := g) fun s => by
    obtain ⟨c, hc⟩ := isConj_iff.1 (hg s)
    refine ⟨c⁻¹, ?_⟩
    rw [inr_smul_eq_smul, inl_smul_eq_conj, inv_inv]
    conv_rhs => rw [← hc]
    group
  refine ⟨x * g * x⁻¹, (FixedPoints.mem_subgroup S Γ _).2 fun s => ?_, isConj_iff.2 ⟨x⁻¹, by group⟩⟩
  rw [← inl_smul_eq_conj (S := S), ← inr_smul_eq_smul (Γ := Γ)]
  exact hx s

/-- **The conjugacy classes of `C_Γ(S)` are the `S`-invariant conjugacy classes of `Γ`**: for an
action of `S` on `Γ` of coprime order with `S` or `Γ` solvable, sending a class of `C_Γ(S)` to the
class of `Γ` containing it is a bijection onto the classes fixed by `S`. -/
theorem bijOn_conjClasses_map_subtype_fixedPoints_subgroup_of_coprime
    (hcop : Nat.Coprime (Nat.card S) (Nat.card Γ))
    (hsolv : Group.IsSolvable S ∨ Group.IsSolvable Γ) :
    Set.BijOn (ConjClasses.map (FixedPoints.subgroup S Γ).subtype) Set.univ
      {K : ConjClasses Γ | ∀ s : S, MulDistribMulAction.toMulAut S Γ s • K = K} := by
  refine ⟨fun K _ s => ?_, fun K _ K' _ h => ?_, fun K hK => ?_⟩
  · obtain ⟨t, rfl⟩ := ConjClasses.exists_rep K
    rw [ConjClasses.map_mk, MulAut.smul_conjClasses_mk]
    exact congrArg ConjClasses.mk ((FixedPoints.mem_subgroup S Γ _).1 t.property s)
  · obtain ⟨t, rfl⟩ := ConjClasses.exists_rep K
    obtain ⟨t', rfl⟩ := ConjClasses.exists_rep K'
    rw [ConjClasses.map_mk, ConjClasses.map_mk, ConjClasses.mk_eq_mk_iff_isConj] at h
    exact ConjClasses.mk_eq_mk_iff_isConj.2
      ((isConj_coe_fixedPoints_subgroup_iff_of_coprime hcop hsolv).1 h)
  · obtain ⟨g, rfl⟩ := ConjClasses.exists_rep K
    obtain ⟨t, ht, htg⟩ := exists_mem_fixedPoints_subgroup_isConj_of_coprime hcop hsolv fun s => by
      have := hK s
      rwa [MulAut.smul_conjClasses_mk, ConjClasses.mk_eq_mk_iff_isConj] at this
    exact ⟨ConjClasses.mk ⟨t, ht⟩, Set.mem_univ _, ConjClasses.mk_eq_mk_iff_isConj.2 htg⟩

/-- **`C_Γ(S)` has as many conjugacy classes as there are `S`-invariant conjugacy classes of `Γ`**,
for an action of `S` on `Γ` of coprime order with `S` or `Γ` solvable. -/
theorem natCard_conjClasses_fixedPoints_subgroup_eq_natCard_invariant_conjClasses_of_coprime
    (hcop : Nat.Coprime (Nat.card S) (Nat.card Γ))
    (hsolv : Group.IsSolvable S ∨ Group.IsSolvable Γ) :
    Nat.card (ConjClasses (FixedPoints.subgroup S Γ)) =
      Nat.card {K : ConjClasses Γ // ∀ s : S, MulDistribMulAction.toMulAut S Γ s • K = K} :=
  (Nat.card_congr (Equiv.Set.univ _).symm).trans
    (Nat.card_congr ((bijOn_conjClasses_map_subtype_fixedPoints_subgroup_of_coprime hcop
      hsolv).equiv _))

end Conjugation

section Translation

open scoped SemidirectProduct.AffineAction

private theorem inl_smul_set (x : Γ) (A : Set Γ) :
    (inl x : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S) • A = x • A := by
  ext
  simp [Set.mem_smul_set]

private theorem inr_smul_set (s : S) (A : Set Γ) :
    (inr s : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S) • A = s • A := by
  ext
  simp [Set.mem_smul_set]

/-- **A coset `g H` with `s • g ∈ g H` for all `s` meets `C_Γ(S)`**, for an action of `S` on `Γ` of
coprime order with `S` or `Γ` solvable: if `g⁻¹ * (s • g) ∈ H` for every `s`, then `g H` contains
an element fixed by `S`. For `S`-invariant `H` the hypothesis says exactly that the coset `g H` is
`S`-invariant; in general `H` need not be `S`-invariant, since the hypothesis passes to the largest
`S`-invariant subgroup of `H`. -/
theorem exists_mem_fixedPoints_subgroup_inv_mul_mem_of_coprime
    (hcop : Nat.Coprime (Nat.card S) (Nat.card Γ))
    (hsolv : Group.IsSolvable S ∨ Group.IsSolvable Γ) {H : Subgroup Γ}
    {g : Γ} (hg : ∀ s : S, g⁻¹ * (s • g) ∈ H) :
    ∃ c ∈ FixedPoints.subgroup S Γ, g⁻¹ * c ∈ H := by
  -- Replace `H` by its largest `S`-invariant subgroup `H₀`, which still contains every
  -- `g⁻¹ * (s • g)`.
  let H₀ : Subgroup Γ := ⨅ s : S, H.comap (MulDistribMulAction.toMonoidHom Γ s)
  have hmem {h : Γ} : h ∈ H₀ ↔ ∀ s : S, s • h ∈ H := by simp [H₀]
  have hg₀ (s : S) : g⁻¹ * (s • g) ∈ H₀ := hmem.2 fun t => by
    have : t • (g⁻¹ * s • g) = (g⁻¹ * t • g)⁻¹ * (g⁻¹ * (t * s) • g) := by
      simp [smul_mul', smul_inv', mul_smul, mul_assoc]
    rw [this]
    exact H.mul_mem (H.inv_mem (hg t)) (hg (t * s))
  -- `S` fixes `H₀` and `g H₀` in the action of `Γ ⋊ S` on subsets of `Γ`.
  have hω (s : S) :
      (inr s : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S) • (H₀ : Set Γ) = H₀ := by
    rw [inr_smul_set]
    refine Set.Subset.antisymm (Set.smul_set_subset_iff.2 fun h hh => ?_) fun h hh => ?_
    · exact hmem.2 fun t => by rw [← mul_smul]; exact hmem.1 hh _
    · refine Set.mem_smul_set.2 ⟨s⁻¹ • h, hmem.2 fun t => ?_, smul_inv_smul s h⟩
      rw [← mul_smul]
      exact hmem.1 hh _
  obtain ⟨c, hc, hcg⟩ := exists_forall_apply_eq_and_inl_smul_eq_of_coprime hcop hsolv hω
    (x := g) fun s => by
      rw [← mul_smul, inr_mul_inl, mul_smul, hω, inl_smul_set, inl_smul_set, leftCoset_eq_iff]
      simpa using H₀.inv_mem (hg₀ s)
  refine ⟨c, (FixedPoints.mem_subgroup S Γ c).2 hc, ?_⟩
  rw [inl_smul_set, inl_smul_set] at hcg
  simpa using hmem.1 ((leftCoset_eq_iff H₀).1 hcg.symm) 1

end Translation

end FixedPointSubgroup

end TauCeti
