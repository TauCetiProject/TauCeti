/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.CoweightLattice
public import TauCeti.LinearAlgebra.RootSystem.IntegralDominance
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.DominantRepresentative
import TauCeti.LinearAlgebra.RootSystem.CoweightLattice.Automorphism
import TauCeti.LinearAlgebra.RootSystem.Reduced
import TauCeti.LinearAlgebra.RootSystem.Weyl.DominantIntegral

/-!
# The least dominant weight above a weight, and dominant subtraction

Let `b` be a base of a finite crystallographic root pairing `P` over a linearly ordered ring, and
compare weights by integral root dominance: `x ≤ y` when `y - x` is a natural combination of simple
roots (`RootPairing.rootLE`).

A nonempty set of dominant weights that is bounded below has a greatest lower bound, and this bound
is again dominant (`RootPairing.exists_glb_mem_dominantChamber`). Its coordinates in the simple
roots, relative to any lower bound, are the minima of those of the members. At a simple root `αₖ`
choose a member with the least `αₖ`-coordinate: the greatest lower bound differs from it by a
natural combination of the *other* simple roots, which pair nonpositively with `αₖ^∨`.

Over an Archimedean ring every weight `x` lies below a dominant one. So there is a **least dominant
weight above `x`**, `RootPairing.leastDominant P b x`, with the universal property

`leastDominant x ≤ y ↔ x ≤ y` for dominant `y`

(`RootPairing.leastDominant_rootLE_iff`). For dominant weights `lam` and `mu` the weight
`leastDominant (lam - mu)` is He's **dominant subtraction** `lam -_dom mu`, the least dominant `nu`
with `lam ≤ nu + mu` (`RootPairing.leastDominant_sub_rootLE_iff`). It equals `lam - mu` when that is
dominant (`RootPairing.leastDominant_eq_self_iff`), subtracting twice is subtracting the sum
(`RootPairing.leastDominant_leastDominant_sub`), and for integral weights `lam -_dom mu` lies below
the dominant representative of `lam - u mu'` for every `u` in the Weyl group and every dominant
`mu' ≤ mu` (`RootPairing.leastDominant_sub_rootLE_dominantRepresentative`).

The difference `leastDominant x - x` lies in the root lattice, so `leastDominant x` stays in every
lattice containing `x` and the simple roots. The roots need not span: central directions are
retained. For coweights use `P.flip` and `b.flip`.

## Main definitions

* `RootPairing.leastDominant P b x`: the least dominant weight above `x`.

## Main results

* `RootPairing.exists_glb_mem_dominantChamber`: **greatest lower bounds of dominant weights are
  dominant.**
* `RootPairing.leastDominant_rootLE_iff`: the universal property of the least dominant weight.
* `RootPairing.leastDominant_leastDominant_sub`: iterated subtraction.
* `RootPairing.leastDominant_sub_rootLE_dominantRepresentative`: the bound by Weyl translates.
* `RootPairing.mem_posRootCone_of_mem_dominantChamber_of_mem_rootSpan`: a dominant weight in the
  root lattice is a natural combination of simple roots.
* `RootPairing.rootLE_dominantRepresentative`: an integral weight lies below its dominant
  representative.

## References

* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, Proposition 5.1 and Corollaries 5.3–5.4.
* J. R. Stembridge, *The partial order of dominant weights*, Adv. Math. 136 (1998), 340–364, §1
  (dominant weights in one class modulo the root lattice form a lattice).
-/

public section

open TauCeti

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [P.IsCrystallographic] (b : P.Base)

/-- **Greatest lower bounds of dominant weights are dominant.** A nonempty set `T` of dominant
weights with a lower bound `x` in integral root dominance has a greatest lower bound `z`, and `z`
is dominant. The bound `x` need not be dominant. -/
theorem exists_glb_mem_dominantChamber {T : Set M} (hT : T.Nonempty)
    (hdom : T ⊆ dominantChamber P b) {x : M} (hx : ∀ y ∈ T, P.rootLE b x y) :
    ∃ z ∈ dominantChamber P b, ∀ u, P.rootLE b u z ↔ ∀ y ∈ T, P.rootLE b u y := by
  classical
  have : Nonempty T := hT.to_subtype
  choose n hn using fun y : T ↦ (P.rootLE_iff_exists_nat b).mp (hx y y.property)
  -- The coordinates of `z` relative to `x` are the minima of those of the members of `T`.
  let m : ι → ℕ := fun i ↦ ⨅ y, n y i
  have hm (y : T) (i : ι) : m i ≤ n y i := ciInf_le (OrderBot.bddBelow _) y
  have hmem (i : ι) : ∃ y, n y i = m i := ciInf_mem fun y ↦ n y i
  let z := x + ∑ i ∈ b.support, m i • P.root i
  have hz (y : T) : (y : M) = z + ∑ i ∈ b.support, (n y i - m i) • P.root i := by
    rw [add_assoc, ← Finset.sum_add_distrib, ← sub_eq_iff_eq_add', hn y]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← add_nsmul, Nat.add_sub_cancel' (hm y i)]
  have hzy (y : T) : P.rootLE b z y :=
    (P.rootLE_iff_exists_nat b).mpr ⟨_, sub_eq_iff_eq_add'.mpr (hz y)⟩
  refine ⟨z, (mem_dominantChamber P b z).mpr fun k hk ↦ ?_, fun u ↦
    ⟨fun h y hy ↦ P.rootLE_trans b h (hzy ⟨y, hy⟩), fun h ↦ ?_⟩⟩
  · -- A member with the least coordinate at `αₖ` exceeds `z` by other simple roots only.
    obtain ⟨y, hy⟩ := hmem k
    have hsum := P.coroot'_sum_nsmul_root_nonpos b hk (c := fun i ↦ n y i - m i)
      (Nat.sub_eq_zero_of_le hy.le)
    have hpos := (mem_dominantChamber P b y).mp (hdom y.property) k hk
    rw [hz y, map_add] at hpos
    exact hpos.trans (add_le_of_nonpos_right hsum)
  · -- `u` differs from `x` by an integral combination of simple roots, compared coordinatewise.
    choose p hp using fun y : T ↦ (P.rootLE_iff_exists_nat b).mp (h y y.property)
    obtain ⟨y₀⟩ := ‹Nonempty T›
    let c : b.support → ℤ := fun i ↦ n y₀ i - p y₀ i
    have hu : u = x + ∑ i, c i • P.root i := by
      have h₀ : u - x =
          ∑ i ∈ b.support, n y₀ i • P.root i - ∑ i ∈ b.support, p y₀ i • P.root i := by
        rw [← hn, ← hp, sub_sub_sub_cancel_left]
      rw [← sub_eq_iff_eq_add', h₀, ← Finset.sum_sub_distrib, ← Finset.sum_coe_sort b.support]
      simp [c, sub_smul]
    have hcoord (a : ι → ℕ) : ∑ i ∈ b.support, a i • P.root i =
        ∑ i : b.support, (a i : ℤ) • P.root i := by
      rw [← Finset.sum_coe_sort b.support]
      simp
    rw [hu, rootLE_add_left_iff, hcoord, rootLE_sum_int_iff]
    intro i
    obtain ⟨y, hy⟩ := hmem i
    have hle := h y y.property
    rw [hu, ← sub_add_cancel (y : M) x, hn y, add_comm _ x, rootLE_add_left_iff, hcoord,
      rootLE_sum_int_iff] at hle
    exact (hle i).trans_eq congr(($hy : ℤ))

/-- **A dominant weight in the root lattice is a natural combination of simple roots.** -/
theorem mem_posRootCone_of_mem_dominantChamber_of_mem_rootSpan [P.IsReduced] {x : M}
    (hx : x ∈ dominantChamber P b) (hQ : x ∈ P.rootSpan ℤ) : x ∈ posRootCone P b := by
  have := P.flip_isReduced
  obtain ⟨y, h0, hxy⟩ := (P.exists_rootLE_and_rootLE_iff b (x := 0) (y := -x)).mpr (by simpa)
  -- `-y` is a common lower bound of `0` and `x`. Their greatest lower bound is dominant and at most
  -- `0`, so it is `0`.
  rw [← P.rootLE_neg_iff, neg_zero] at h0
  rw [← P.rootLE_neg_iff, neg_neg] at hxy
  obtain ⟨z, hz, hglb⟩ := P.exists_glb_mem_dominantChamber b (T := {0, x})
    (Set.insert_nonempty _ _) (Set.pair_subset (zero_mem_dominantChamber P b) hx) (x := -y)
    (by simp [h0, hxy])
  have hle := (hglb z).mp (P.rootLE_refl b z)
  have hz0 : z = 0 := eq_zero_of_mem_dominantChamber_of_neg_mem_posRootCone P b hz <| by
    simpa [rootLE_iff_sub_mem_posRootCone] using hle 0 (by simp)
  rw [← P.rootLE_zero_left_iff, ← hz0]
  exact hle x (by simp)

/-! ### Integral weights and their dominant representatives -/

section DominantRepresentative

variable {P} [P.IsReduced]

/-- **An integral weight lies below its dominant representative** in integral root dominance: the
difference is a natural combination of simple roots. -/
theorem rootLE_dominantRepresentative {x : M} (hint : x ∈ P.flip.coweightLattice) :
    P.rootLE b x (P.dominantRepresentative b x) := by
  obtain ⟨w, hw : w • x = P.dominantRepresentative b x⟩ := P.dominantRepresentative_mem_orbit b x
  have hwx : w • x ∈ P.flip.coweightLattice := by
    rw [Subgroup.smul_def]
    exact Equiv.smul_mem_coweightLattice_flip _ hint
  have hdom := P.dominantRepresentative_mem_dominantChamber b x
  rw [← hw] at hdom ⊢
  simpa only [inv_smul_smul] using
    rootLE_weylGroup_smul_of_mem_dominantChamber_of_mem_coweightLattice b hdom hwx w⁻¹

/-- An integral weight differs from its dominant representative by an element of the root
lattice. -/
theorem dominantRepresentative_sub_self_mem_rootSpan {x : M} (hint : x ∈ P.flip.coweightLattice) :
    P.dominantRepresentative b x - x ∈ P.rootSpan ℤ :=
  (P.exists_rootLE_and_rootLE_iff b).mp
    ⟨_, P.rootLE_refl b _, rootLE_dominantRepresentative b hint⟩

end DominantRepresentative

/-! ### The least dominant weight above a weight -/

section Archimedean

variable [Archimedean R] [P.IsReduced]

private theorem exists_leastDominant (x : M) :
    ∃ z ∈ dominantChamber P b, ∀ y ∈ dominantChamber P b, P.rootLE b z y ↔ P.rootLE b x y := by
  obtain ⟨y₀, hy₀, hxy₀⟩ := P.exists_mem_dominantChamber_rootLE b x
  obtain ⟨z, hz, hglb⟩ := P.exists_glb_mem_dominantChamber b
    (T := {y ∈ dominantChamber P b | P.rootLE b x y}) ⟨y₀, hy₀, hxy₀⟩ (Set.sep_subset _ _)
    (x := x) fun _ hy ↦ hy.2
  exact ⟨z, hz, fun y hy ↦ ⟨P.rootLE_trans b ((hglb x).mpr fun _ h ↦ h.2),
    fun h ↦ (hglb z).mp (P.rootLE_refl b z) y ⟨hy, h⟩⟩⟩

/-- **The least dominant weight above `x`** in integral root dominance, characterized by
`RootPairing.leastDominant_mem_dominantChamber` and `RootPairing.leastDominant_rootLE_iff`. For
`x = lam - mu` with `lam` and `mu` dominant this is He's dominant subtraction `lam -_dom mu`. -/
noncomputable def leastDominant (x : M) : M :=
  (P.exists_leastDominant b x).choose

/-- The least dominant weight above `x` is dominant. -/
theorem leastDominant_mem_dominantChamber (x : M) :
    P.leastDominant b x ∈ dominantChamber P b :=
  (P.exists_leastDominant b x).choose_spec.1

variable {P b}

/-- **The universal property of the least dominant weight**: a dominant weight lies above
`leastDominant x` exactly when it lies above `x`. -/
theorem leastDominant_rootLE_iff {x y : M} (hy : y ∈ dominantChamber P b) :
    P.rootLE b (P.leastDominant b x) y ↔ P.rootLE b x y :=
  (P.exists_leastDominant b x).choose_spec.2 y hy

variable (P b)

/-- A weight lies below the least dominant weight above it. -/
@[simp]
theorem rootLE_leastDominant (x : M) : P.rootLE b x (P.leastDominant b x) :=
  (leastDominant_rootLE_iff (P.leastDominant_mem_dominantChamber b x)).mp (P.rootLE_refl b _)

variable {P b}

/-- **Characterization of the least dominant weight above `x`**: it is dominant, lies above `x`,
and lies below every dominant weight above `x`. -/
theorem eq_leastDominant_iff {x z : M} :
    z = P.leastDominant b x ↔ z ∈ dominantChamber P b ∧ P.rootLE b x z ∧
      ∀ y ∈ dominantChamber P b, P.rootLE b x y → P.rootLE b z y := by
  refine ⟨?_, fun ⟨hz, hxz, h⟩ ↦ P.rootLE_antisymm b
    (h _ (P.leastDominant_mem_dominantChamber b x) (P.rootLE_leastDominant b x))
    ((leastDominant_rootLE_iff hz).mpr hxz)⟩
  rintro rfl
  exact ⟨P.leastDominant_mem_dominantChamber b x, P.rootLE_leastDominant b x,
    fun y hy ↦ (leastDominant_rootLE_iff hy).mpr⟩

/-- A weight is the least dominant weight above itself exactly when it is dominant. -/
@[simp]
theorem leastDominant_eq_self_iff {x : M} :
    P.leastDominant b x = x ↔ x ∈ dominantChamber P b := by
  rw [eq_comm, eq_leastDominant_iff, and_iff_left ⟨P.rootLE_refl b x, fun _ _ h ↦ h⟩]

/-- A dominant weight is the least dominant weight above itself. This is the form in which `simp`
uses a dominance hypothesis. -/
@[simp]
theorem leastDominant_eq_self {x : M} (hx : x ∈ dominantChamber P b) : P.leastDominant b x = x :=
  leastDominant_eq_self_iff.mpr hx

/-- Taking the least dominant weight is monotone for integral root dominance. -/
theorem leastDominant_mono {x y : M} (h : P.rootLE b x y) :
    P.rootLE b (P.leastDominant b x) (P.leastDominant b y) :=
  (leastDominant_rootLE_iff (P.leastDominant_mem_dominantChamber b y)).mpr
    (P.rootLE_trans b h (P.rootLE_leastDominant b y))

variable (P b)

/-- The least dominant weight above `0` is `0`. -/
@[simp]
theorem leastDominant_zero : P.leastDominant b 0 = 0 :=
  leastDominant_eq_self (zero_mem_dominantChamber P b)

/-- Taking the least dominant weight is idempotent. -/
@[simp]
theorem leastDominant_leastDominant (x : M) :
    P.leastDominant b (P.leastDominant b x) = P.leastDominant b x :=
  leastDominant_eq_self (P.leastDominant_mem_dominantChamber b x)

/-- The least dominant weight above `x` differs from `x` by an element of the root lattice. -/
theorem leastDominant_sub_self_mem_rootSpan (x : M) :
    P.leastDominant b x - x ∈ P.rootSpan ℤ :=
  (P.exists_rootLE_and_rootLE_iff b).mp ⟨_, P.rootLE_refl b _, P.rootLE_leastDominant b x⟩

variable {P b} in
/-- **The least dominant weight stays in every lattice containing the simple roots**, such as the
image of the character lattice of an isogenous root datum. -/
theorem leastDominant_mem {S : Type*} [SetLike S M] [AddSubmonoidClass S M] {L : S}
    (hL : ∀ i ∈ b.support, P.root i ∈ L) {x : M} (hx : x ∈ L) : P.leastDominant b x ∈ L := by
  obtain ⟨n, hn⟩ := (P.rootLE_iff_exists_nat b).mp (P.rootLE_leastDominant b x)
  rw [sub_eq_iff_eq_add'.mp hn]
  exact add_mem hx (sum_mem fun i hi ↦ nsmul_mem (hL i hi) (n i))

variable {P b} in
/-- **Equivariance**: an automorphism preserving the base commutes with taking the least dominant
weight. -/
theorem leastDominant_smul_of_mem_basedAut {g : P.Aut} (hg : g ∈ b.basedAut) (x : M) :
    P.leastDominant b (g • x) = g • P.leastDominant b x := by
  have hle {g : P.Aut} (hg : g ∈ b.basedAut) (y z : M) :
      P.rootLE b (g • y) (g • z) ↔ P.rootLE b y z :=
    Equiv.rootLE_weightMap_iff g b (fun i ↦ by
      rw [← Finset.mem_coe, ← Base.mem_basedAut_iff.mp hg]
      exact g.indexEquiv.injective.mem_set_image) y z
  refine (eq_leastDominant_iff.mpr ⟨(Base.smul_mem_dominantChamber_iff_of_mem_basedAut hg).mpr
      (P.leastDominant_mem_dominantChamber b x),
    (hle hg _ _).mpr (P.rootLE_leastDominant b x), fun y hy hxy ↦ ?_⟩).symm
  rw [← smul_inv_smul g y, hle hg] at hxy ⊢
  exact (leastDominant_rootLE_iff
    ((Base.smul_mem_dominantChamber_iff_of_mem_basedAut (inv_mem hg)).mpr hy)).mpr hxy

/-! ### Dominant subtraction -/

variable {P b}

/-- **Dominant subtraction**: `leastDominant (x - y)` is the least dominant weight `z` with
`x ≤ z + y`. -/
theorem leastDominant_sub_rootLE_iff {x y z : M} (hz : z ∈ dominantChamber P b) :
    P.rootLE b (P.leastDominant b (x - y)) z ↔ P.rootLE b x (z + y) := by
  rw [leastDominant_rootLE_iff hz, ← P.rootLE_add_right_iff b _ _ y, sub_add_cancel]

/-- **Iterated dominant subtraction**: subtracting `y` and then a dominant weight `z` is subtracting
`y + z`. Here `x` stands for the difference already formed. -/
@[simp]
theorem leastDominant_leastDominant_sub {z : M} (hz : z ∈ dominantChamber P b) (x : M) :
    P.leastDominant b (P.leastDominant b x - z) = P.leastDominant b (x - z) := by
  refine (eq_leastDominant_iff.mpr ⟨P.leastDominant_mem_dominantChamber b _, ?_, fun y hy h ↦ ?_⟩)
  · refine P.rootLE_trans b ?_ (P.rootLE_leastDominant b _)
    simp [sub_eq_add_neg]
  · rw [leastDominant_sub_rootLE_iff hy,
      leastDominant_rootLE_iff (add_mem_dominantChamber P b hy hz)]
    simpa using (P.rootLE_add_right_iff b _ _ z).mpr h

/-- **Subtracting `y` from a dominant weight `x` gives a weight below `x` exactly when `0 ≤ y`**,
that is, when `y` is a natural combination of simple roots. -/
theorem leastDominant_sub_rootLE_self_iff {x y : M} (hx : x ∈ dominantChamber P b) :
    P.rootLE b (P.leastDominant b (x - y)) x ↔ y ∈ posRootCone P b := by
  rw [leastDominant_sub_rootLE_iff hx, rootLE_iff_sub_mem_posRootCone, add_sub_cancel_left]

/-- Subtracting a dominant element `y` of the root lattice from a dominant weight `x` gives a weight
below `x`. -/
theorem leastDominant_sub_rootLE_self {x y : M} (hx : x ∈ dominantChamber P b)
    (hy : y ∈ dominantChamber P b) (hQ : y ∈ P.rootSpan ℤ) :
    P.rootLE b (P.leastDominant b (x - y)) x :=
  (leastDominant_sub_rootLE_self_iff hx).mpr
    (P.mem_posRootCone_of_mem_dominantChamber_of_mem_rootSpan b hy hQ)

/-- **Dominant subtraction is bounded by Weyl translates**: if `y'` is dominant and `y' ≤ y`, then
`leastDominant (x - y)` lies below the dominant representative of `x - w y'` for every `w` in the
Weyl group. Every coroot is assumed to take integer values on `x` and `y'`. -/
theorem leastDominant_sub_rootLE_dominantRepresentative {x y y' : M}
    (hy' : y' ∈ dominantChamber P b) (hle : P.rootLE b y' y) (hx : x ∈ P.flip.coweightLattice)
    (hint : y' ∈ P.flip.coweightLattice) (w : P.weylGroup) :
    P.rootLE b (P.leastDominant b (x - y)) (P.dominantRepresentative b (x - w • y')) := by
  rw [leastDominant_sub_rootLE_iff (P.dominantRepresentative_mem_dominantChamber b _)]
  have hw : w • y' ∈ P.flip.coweightLattice := by
    rw [Subgroup.smul_def]
    exact Equiv.smul_mem_coweightLattice_flip _ hint
  simpa using P.rootLE_add b (rootLE_dominantRepresentative b (sub_mem hx hw))
    (P.rootLE_trans b
      (rootLE_weylGroup_smul_of_mem_dominantChamber_of_mem_coweightLattice b hy' hint w) hle)

end Archimedean

end RootPairing
