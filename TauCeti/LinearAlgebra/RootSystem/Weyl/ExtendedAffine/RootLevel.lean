/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Conjugation

/-!
# The affine roots that are nonnegative on a translate of the base alcove

Let `b` be a base of a root pairing `P` with coweight space `N`, let `A` be its fundamental alcove,
and let `f` be an affine automorphism of `N`, such as an element of the extended affine Weyl group
`W_ext = P∨ ⋊ W`. As in `RootPairing.IsShrunken`, the base alcove is `-A`, on which every positive
root takes values in `(-1, 0)`. For a root `αᵢ` this file studies the set

`L_i(f) = {k ∈ ℤ | αᵢ + k ≥ 0 on f(-A)}`

(`RootPairing.Base.affineRootLevels`). For `f ∈ W_ext` it is the half-line `{k | m ≤ k}` for an
integer `m` (`RootPairing.Base.exists_affineRootLevels_eq_Ici`), because `αᵢ` takes its values on
`f(-A)` strictly between two consecutive integers `-m` and `1 - m`
(`RootPairing.Base.exists_forall_root'_apply_neg_mem_Ioo`). For `f = 1` the integer `m` is `1` for a
positive root and `0` for a negative one.

These sets describe the intersections of root groups with conjugates of an Iwahori subgroup. Let
`G` be a split group over a discretely valued field with ring of integers `𝒪` and uniformizer
`ϖ`, let `I` be the Iwahori subgroup fixing `-A`, and let the affine root `αᵢ + k` have root group
`U_{αᵢ}(ϖ^k 𝒪)`. Then `U_{αᵢ} ∩ f I f⁻¹` is the union of the groups `U_{αᵢ}(ϖ^k 𝒪)` for
`k ∈ L_i(f)`. So the inclusion `L_i(f) ⊆ L_i(g)` expresses
`U_{αᵢ} ∩ f I f⁻¹ ⊆ U_{αᵢ} ∩ g I g⁻¹`, and strict inclusions correspond. No group is constructed
here: the statements below are about the root pairing alone.

## Main definitions

* `RootPairing.Base.affineRootLevels`: the set `L_i(f)`.

## Main results

* `RootPairing.Base.affineRootLevels_coweightAffineHom_mul`: `L_{g i}(g f) = L_i(f)` for an
  automorphism `g` of `P`.
* `RootPairing.Base.affineRootLevels_mul_coweightAffineHom`: `L_i(f δ) = L_i(f)` for a based
  automorphism `δ`.
* `RootPairing.Base.exists_affineRootLevels_eq_Ici`: `L_i(f)` is a half-line for `f ∈ W_ext`.
* `RootPairing.Base.affineRootLevels_subset_Ici_iff`: for `f ∈ W_ext`, the inclusion
  `L_i(f) ⊆ {k | c ≤ k}` is the inequality `αᵢ < 1 - c` on `f(-A)`.
* `RootPairing.Base.affineRootLevels_coweightAffineHom_mul_subset`: if `αᵢ` is negative on `f(-A)`,
  then `L_{g i}(g f) ⊆ L_{g i}(1)` for every automorphism `g` of `P`.
* `RootPairing.Base.forall_root'_constVAdd_neg_mul_coweightAffineHom_apply_neg_neg_iff`: for which
  `λ ∈ P∨` and `y ∈ W` the element `t_{-λ} y` maps `-A` into the antidominant chamber.
* `RootPairing.Base.mem_affineRootLevels_reflectionPerm_self`: for `f ∈ W_ext`, the integer `k`
  lies in `L_{-i}(f)` exactly when `-k` does not lie in `L_i(f)`.

## References

* U. Görtz, T. J. Haines, R. E. Kottwitz and D. C. Reuman, *Affine Deligne–Lusztig varieties in
  affine flag varieties*, Compositio Math. 146 (2010), 1339–1382 (the integers `k(α, 𝐚)` attached
  to a root and an alcove).
-/

public section

open Set TauCeti

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} (b : P.Base)

section Definition

variable [CharZero R] [Finite ι] [Nonempty ι] [Preorder R]

/-- The integers `k` for which the affine root `αᵢ + k` is nonnegative on the image `f(-A)` of the
base alcove `-A`, where `A = RootPairing.fundamentalAlcove P b`. For the Iwahori subgroup `I` fixing
`-A` these are the `k` for which the root group of `αᵢ + k` lies in `f I f⁻¹`. -/
def affineRootLevels (i : ι) (f : N ≃ᵃ[R] N) : Set ℤ :=
  {k | ∀ x ∈ fundamentalAlcove P b, 0 ≤ P.root' i (f (-x)) + k}

variable {b} {i : ι} {f : N ≃ᵃ[R] N} {k : ℤ}

@[simp]
lemma mem_affineRootLevels :
    k ∈ b.affineRootLevels i f ↔ ∀ x ∈ fundamentalAlcove P b, 0 ≤ P.root' i (f (-x)) + k :=
  Iff.rfl

variable (b i f) in
/-- **An automorphism `g` of the root pairing carries the levels of `αᵢ` on `f(-A)` to those of
`α_{g i}` on `g f(-A)`.** -/
@[simp]
theorem affineRootLevels_coweightAffineHom_mul (g : P.Aut) :
    b.affineRootLevels (g.indexEquiv i) (P.coweightAffineHom g * f) = b.affineRootLevels i f := by
  ext k
  simp only [mem_affineRootLevels, AffineEquiv.coe_mul, Function.comp_apply,
    coweightAffineHom_apply, Equiv.root'_coweightEquiv_symm_apply,
    _root_.Equiv.symm_apply_apply]

variable (b f) in
/-- Translating by `x` lowers the levels of a root by its value at `x`. -/
theorem mem_affineRootLevels_constVAdd_mul {x : N} {n : ℤ} (hn : P.root' i x = n) :
    k ∈ b.affineRootLevels i (AffineEquiv.constVAdd R N x * f) ↔
      n + k ∈ b.affineRootLevels i f := by
  simp only [mem_affineRootLevels, AffineEquiv.coe_mul, Function.comp_apply,
    AffineEquiv.constVAdd_apply, vadd_eq_add, map_add, hn, Int.cast_add, add_left_comm, add_assoc]

variable [IsDomain R] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]

variable (i f) in
/-- Multiplying `f` on the right by a based automorphism does not change the levels, because a based
automorphism preserves the base alcove. -/
theorem affineRootLevels_mul_coweightAffineHom {δ : P.Aut} (hδ : δ ∈ b.basedAut) :
    b.affineRootLevels i (f * P.coweightAffineHom δ) = b.affineRootLevels i f := by
  ext k
  conv_rhs => rw [mem_affineRootLevels, ← image_coweightAffineHom_fundamentalAlcove hδ,
    forall_mem_image]
  simp only [mem_affineRootLevels, AffineEquiv.coe_mul, Function.comp_apply,
    coweightAffineHom_apply, map_neg]

end Definition

section LinearOrder

variable [LinearOrder R] [IsStrictOrderedRing R] [Finite ι] [Nonempty ι] [P.IsCrystallographic]
  [P.IsReduced] [P.IsIrreducible] {b} {i : ι} {f : N ≃ᵃ[R] N} {x : N} {k : ℤ}

/-- **On the image of the base alcove under an element of the extended affine Weyl group, a root
takes its values strictly between two consecutive integers `-m` and `1 - m`.** -/
theorem exists_forall_root'_apply_neg_mem_Ioo (hf : f ∈ P.extendedAffineWeylGroup) (i : ι) :
    ∃ m : ℤ, ∀ x ∈ fundamentalAlcove P b, P.root' i (f (-x)) ∈ Ioo (-m : R) (1 - m) := by
  obtain ⟨j, n, hj⟩ := P.exists_root'_apply_eq_add_intCast_of_mem_extendedAffineWeylGroup hf i
  obtain ⟨l, hl⟩ := exists_intCast_lt_root'_lt (P := P) (b := b) j
  refine ⟨l + 1 - n, fun x hx ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := hl x hx
  rw [hj, map_neg]
  push_cast
  constructor <;> linarith

/-- An element of the extended affine Weyl group carries the base alcove off all root
hyperplanes. -/
theorem root'_apply_neg_ne_intCast (hf : f ∈ P.extendedAffineWeylGroup)
    (hx : x ∈ fundamentalAlcove P b) (i : ι) (k : ℤ) : P.root' i (f (-x)) ≠ k :=
  P.root'_apply_ne_intCast_of_mem_extendedAffineWeylGroup hf (fun j l h ↦
    root'_ne_intCast_of_mem_fundamentalAlcove hx j (-l) (by simp [← h])) i k

/-- For an element `f` of the extended affine Weyl group, `k` is a level of `αᵢ` on `f(-A)` as soon
as `αᵢ + k` is nonnegative at one point of `f(-A)`. -/
theorem mem_affineRootLevels_iff_of_mem (hf : f ∈ P.extendedAffineWeylGroup)
    (hx : x ∈ fundamentalAlcove P b) :
    k ∈ b.affineRootLevels i f ↔ 0 ≤ P.root' i (f (-x)) + k := by
  refine ⟨fun h ↦ h x hx, fun h y hy ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_forall_root'_apply_neg_mem_Ioo (b := b) hf i
  have hmk : m - 1 < k := by
    have : (m : R) - 1 < k := by linarith [(hm x hx).2]
    exact_mod_cast this
  have : (m : R) ≤ k := by exact_mod_cast Int.sub_one_lt_iff.1 hmk
  linarith [(hm y hy).1]

end LinearOrder

section Field

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} {b : P.Base} [Finite ι]
  [Nonempty ι] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] {i : ι} {f g : N ≃ᵃ[R] N}
  {k : ℤ}

omit [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] in
/-- If `αᵢ < 1 - c` on `f(-A)`, then all levels of `αᵢ` on `f(-A)` are at least `c`. This holds for
every affine automorphism `f`; see `RootPairing.Base.affineRootLevels_subset_Ici_iff` for the
converse on the extended affine Weyl group. -/
theorem affineRootLevels_subset_Ici {c : ℤ}
    (h : ∀ x ∈ fundamentalAlcove P b, P.root' i (f (-x)) < 1 - c) :
    b.affineRootLevels i f ⊆ Ici c := fun k hk ↦ by
  obtain ⟨x, hx⟩ := fundamentalAlcove_nonempty b
  have : (c : R) < k + 1 := by linarith [h x hx, hk x hx]
  exact Int.lt_add_one_iff.1 (by exact_mod_cast this)

/-- **For an element of the extended affine Weyl group the levels of a root form a half-line.** -/
theorem exists_affineRootLevels_eq_Ici (hf : f ∈ P.extendedAffineWeylGroup) (i : ι) :
    ∃ m : ℤ, b.affineRootLevels i f = Ici m := by
  obtain ⟨m, hm⟩ := exists_forall_root'_apply_neg_mem_Ioo (b := b) hf i
  refine ⟨m, (affineRootLevels_subset_Ici fun x hx ↦ (hm x hx).2).antisymm fun k hk ↦ ?_⟩
  have : (m : R) ≤ k := by exact_mod_cast mem_Ici.1 hk
  exact mem_affineRootLevels.2 fun x hx ↦ by linarith [(hm x hx).1]

/-- **For `f` in the extended affine Weyl group, all levels of `αᵢ` on `f(-A)` are at least `c`
exactly when `αᵢ < 1 - c` on `f(-A)`.** For `c = 1` and `c = 0` this describes the
inclusion of the levels in those of a positive, respectively negative, root on the base alcove
itself. -/
theorem affineRootLevels_subset_Ici_iff (hf : f ∈ P.extendedAffineWeylGroup) {c : ℤ} :
    b.affineRootLevels i f ⊆ Ici c ↔ ∀ x ∈ fundamentalAlcove P b, P.root' i (f (-x)) < 1 - c := by
  refine ⟨fun h x hx ↦ ?_, affineRootLevels_subset_Ici⟩
  by_contra! hle
  have := h ((mem_affineRootLevels_iff_of_mem (k := c - 1) hf hx).2 (by push_cast; linarith))
  simp at this

/-- For a positive root the levels on the base alcove itself are the positive integers. -/
theorem affineRootLevels_one_of_isPos (hi : b.IsPos i) : b.affineRootLevels i 1 = Ici 1 := by
  obtain ⟨x, hx⟩ := fundamentalAlcove_nonempty b
  obtain ⟨h₁, h₂⟩ := mem_fundamentalAlcove_iff_forall_isPos.1 hx i hi
  ext k
  rw [mem_affineRootLevels_iff_of_mem (one_mem _) hx, AffineEquiv.coe_one, id_eq, map_neg, mem_Ici]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : (0 : R) < k := by linarith
    exact_mod_cast this
  · have : (1 : R) ≤ k := by exact_mod_cast h
    linarith

/-- **Opposite roots have complementary levels**: for `f` in the extended affine Weyl group,
`-αᵢ + k` is nonnegative on `f(-A)` exactly when its negative `αᵢ - k` is not. -/
theorem mem_affineRootLevels_reflectionPerm_self (hf : f ∈ P.extendedAffineWeylGroup) :
    k ∈ b.affineRootLevels (P.reflectionPerm i i) f ↔ -k ∉ b.affineRootLevels i f := by
  obtain ⟨x, hx⟩ := fundamentalAlcove_nonempty b
  have hne := root'_apply_neg_ne_intCast hf hx i k
  rw [mem_affineRootLevels_iff_of_mem hf hx, mem_affineRootLevels_iff_of_mem hf hx,
    root'_reflectionPerm_self, LinearMap.neg_apply, not_le, Int.cast_neg]
  exact ⟨fun h ↦ by linarith [lt_of_le_of_ne (by linarith) hne], fun h ↦ by linarith⟩

/-- For a negative root the levels on the base alcove itself are the nonnegative integers. -/
theorem affineRootLevels_one_of_not_isPos (hi : ¬ b.IsPos i) : b.affineRootLevels i 1 = Ici 0 := by
  have hi' : b.IsPos (P.reflectionPerm i i) :=
    (TauCeti.isPos_reflectionPerm_self_iff_mem_negRoots P b i).2
      ((TauCeti.mem_negRoots P b i).2 hi)
  ext k
  rw [← TauCeti.reflectionPerm_self_involutive P i,
    mem_affineRootLevels_reflectionPerm_self (one_mem _),
    affineRootLevels_one_of_isPos hi', mem_Ici, mem_Ici]
  omega

/-- Suppose that `αᵢ` is negative on `f(-A)`, and let `g` be an automorphism of the root pairing.
Then the levels of `α_{g i}` on `g f(-A)` are levels of `α_{g i}` on the base alcove itself: the
root group of `α_{g i}` meets `(g f) I (g f)⁻¹` inside `I`. -/
theorem affineRootLevels_coweightAffineHom_mul_subset
    (hneg : ∀ x ∈ fundamentalAlcove P b, P.root' i (f (-x)) < 0) (g : P.Aut) :
    b.affineRootLevels (g.indexEquiv i) (P.coweightAffineHom g * f) ⊆
      b.affineRootLevels (g.indexEquiv i) 1 := by
  rw [affineRootLevels_coweightAffineHom_mul]
  refine (affineRootLevels_subset_Ici (c := 1) (by simpa using hneg)).trans ?_
  by_cases hi : b.IsPos (g.indexEquiv i)
  · rw [affineRootLevels_one_of_isPos hi]
  · rw [affineRootLevels_one_of_not_isPos hi]
    exact Ici_subset_Ici.2 zero_le_one

/-- For `f` and `g` in the extended affine Weyl group, passing to the opposite root reverses
inclusions between levels. So `U_α ∩ f I f⁻¹ ⊆ U_α ∩ g I g⁻¹` exactly when
`U_{-α} ∩ g I g⁻¹ ⊆ U_{-α} ∩ f I f⁻¹`. -/
theorem affineRootLevels_reflectionPerm_self_subset_iff (hf : f ∈ P.extendedAffineWeylGroup)
    (hg : g ∈ P.extendedAffineWeylGroup) :
    b.affineRootLevels (P.reflectionPerm i i) g ⊆ b.affineRootLevels (P.reflectionPerm i i) f ↔
      b.affineRootLevels i f ⊆ b.affineRootLevels i g := by
  simp only [subset_def, mem_affineRootLevels_reflectionPerm_self hf,
    mem_affineRootLevels_reflectionPerm_self hg, not_imp_not]
  exact (neg_surjective (G := ℤ)).forall
    (p := fun k ↦ k ∈ b.affineRootLevels i f → k ∈ b.affineRootLevels i g) |>.symm

/-- For `f` in the extended affine Weyl group and `x` in the coweight lattice, translating by `x`
gives a subset of the levels of a root exactly when the root is nonpositive at `x`. -/
theorem affineRootLevels_constVAdd_mul_subset_iff (hf : f ∈ P.extendedAffineWeylGroup) {x : N}
    (hx : x ∈ P.coweightLattice) :
    b.affineRootLevels i (AffineEquiv.constVAdd R N x * f) ⊆ b.affineRootLevels i f ↔
      P.root' i x ≤ 0 := by
  obtain ⟨n, hn⟩ := P.mem_coweightLattice.1 hx i
  obtain ⟨m, hm⟩ := exists_affineRootLevels_eq_Ici (b := b) hf i
  simp only [subset_def, mem_affineRootLevels_constVAdd_mul b f hn, hm, mem_Ici, hn,
    Int.cast_nonpos]
  exact ⟨fun h ↦ by linarith [h (m - n) (by omega)], fun h k hk ↦ by omega⟩

/-- Let `λ` be an element of the coweight lattice and let `y ∈ W`. **The element `t_{-λ} y` maps the
base alcove into the antidominant chamber** exactly when `λ` is dominant and not orthogonal to any
positive root made negative by `y⁻¹`. -/
theorem forall_root'_constVAdd_neg_mul_coweightAffineHom_apply_neg_neg_iff
    {lam : N} {y : P.weylGroup} (hlam : lam ∈ P.coweightLattice) :
    (∀ i, b.IsPos i → ∀ v ∈ fundamentalAlcove P b,
        P.root' i ((AffineEquiv.constVAdd R N (-lam) * P.coweightAffineHom y) (-v)) < 0) ↔
      lam ∈ dominantChamber P.flip b.flip ∧ ∀ i ∈ inversions P b y⁻¹, P.root' i lam ≠ 0 := by
  have hval (i : ι) (v : N) :
      P.root' i ((AffineEquiv.constVAdd R N (-lam) * P.coweightAffineHom y) (-v)) =
        -P.root' i lam - P.root' (P.weylGroupToPerm y⁻¹ i) v := by
    obtain ⟨j, rfl⟩ := (P.weylGroupToPerm y).surjective i
    simp [Equiv.root'_coweightEquiv_symm_apply, sub_eq_add_neg]
  have hroot (i : ι) : P.flip.coroot' i lam = P.root' i lam := by
    rw [← P.flip.flip_root', P.flip_flip]
  obtain ⟨v₀, hv₀⟩ := fundamentalAlcove_nonempty b
  simp only [hval, mem_dominantChamber_iff_forall_mem_posRoots, mem_inversions, posRoots_flip,
    mem_posRoots, hroot]
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, fun i hi hlam0 ↦ ?_⟩
    · obtain ⟨n, hn⟩ := P.mem_coweightLattice.1 hlam i
      have hlt := h i hi v₀ hv₀
      have hlt' := root'_lt_one_of_mem_fundamentalAlcove hv₀ (P.weylGroupToPerm y⁻¹ i)
      rw [hn] at hlt ⊢
      have : (-1 : R) < n := by linarith
      have : -1 < n := by exact_mod_cast this
      exact_mod_cast (show 0 ≤ n by omega)
    · have hlt := h i hi.1 v₀ hv₀
      have := root'_neg_of_not_isPos ((mem_fundamentalAlcove P b).1 hv₀).1 hi.2
      linarith
  · rintro ⟨hdom, hne⟩ i hi v hv
    have hnonneg : 0 ≤ P.root' i lam := hdom i hi
    by_cases hyi : b.IsPos (P.weylGroupToPerm y⁻¹ i)
    · linarith [root'_pos_of_isPos ((mem_fundamentalAlcove P b).1 hv).1 hyi]
    · -- The value of `αᵢ` at `lam` is a nonzero natural number, so it is at least `1`.
      obtain ⟨n, hn⟩ := P.mem_coweightLattice.1 hlam i
      have hpos := lt_of_le_of_ne hnonneg (hne i ⟨hi, hyi⟩).symm
      rw [hn] at hpos ⊢
      have : (1 : R) ≤ n := by exact_mod_cast hpos
      linarith [neg_one_lt_root'_of_mem_fundamentalAlcove hv (P.weylGroupToPerm y⁻¹ i)]

end Field

end RootPairing.Base
