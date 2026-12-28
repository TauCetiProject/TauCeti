/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Pointwise.Set.PowSaturation
public import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.OrderFunction
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Separation

/-!
# Fractional ideals of dual semigroups cut out by functions

Let `i : N →+ V` be an integral lattice and `σ` a cone in `V`, with dual semigroup
`P = σ^∨ ∩ M`, `M = Hom(N, ℤ)`. A fractional ideal of `P` is a subset `J ⊆ M` with `P + J ⊆ J`; it
is coherent when it is `P + G` for a nonempty finite set `G`, and saturated when it is its own
saturation `J^sat = {m | c • m ∈ cJ for some c ≠ 0}` (`Set.nsmulSaturation`, with `cJ` the
`c`-fold sum).
For a function `ψ : V → ℝ` the set `J_ψ = {m ∈ M | ⟨m, x⟩ ≥ ψ(x) for all x ∈ σ}`
(`TauCeti.Toric.functionIdeal`) is a saturated fractional ideal of `P`, for any `ψ`. The order
function `ord_J = min_{g ∈ G} g` of `J = P + G` (`TauCeti.Toric.orderFunction`), restricted to `σ`,
depends on `J` only, and `J ⊆ J_{ord_J}`.

For a toric cone `σ` this becomes a bijection, as in Kempf–Knudsen–Mumford–Saint-Donat. Every
finite set of characters is moved into `P` by adding one element of `P`
(`TauCeti.Toric.IsToricCone.exists_mem_dualSemigroup_forall_add_mem`), which reduces fractional
ideals to ideals of `P`, where the saturation identity `(nJ)^sat = J_{n·ord_J}` is known
(`TauCeti.Toric.IsLatticeRational.mem_saturatedMultiple_iff`). The results are:

* `J_{ord_J} = J^sat` for every coherent fractional ideal `J = P + H` with `H` nonempty
  (`TauCeti.Toric.IsToricCone.functionIdeal_orderFunction_eq_nsmulSaturation`), so a coherent
  fractional ideal is saturated exactly when it is `J_{ord_J}`;
* for every minimum `ψ = ord_H` of a finite family `H` of characters, `J_ψ` is a coherent
  fractional ideal whose order function is `ψ` on `σ`
  (`TauCeti.Toric.IsToricCone.exists_finset_functionIdeal_orderFunction_eq`);
* two saturated coherent fractional ideals agree exactly when their order functions agree on `σ`
  (`TauCeti.Toric.IsToricCone.dualSemigroup_add_eq_iff`).

So `J ↦ ord_J` is a bijection from the saturated coherent fractional ideals `J = P + H`, `H`
nonempty, onto the minima of nonempty finite families of characters, restricted to `σ`, with
inverse `ψ ↦ J_ψ`.

## Main declarations

* `TauCeti.Toric.functionIdeal`: the fractional ideal `J_ψ` of a function `ψ`.
* `TauCeti.Toric.dualSemigroup_add_functionIdeal`: `J_ψ` is a fractional ideal, `P + J_ψ = J_ψ`.
* `TauCeti.Toric.nsmul_mem_nsmul_functionIdeal_iff`, `TauCeti.Toric.nsmulSaturation_functionIdeal`:
  `J_ψ` is saturated.
* `TauCeti.Toric.functionIdeal_realCharacter`: `J_g = P + g`, the fractional ideal of a character's
  real extension is principal.
* `TauCeti.Toric.functionIdeal_add_realCharacter`,
  `TauCeti.Toric.add_mem_functionIdeal_add_realCharacter_iff`: translation, `J_{ψ + p} = J_ψ + p`.
* `TauCeti.Toric.subset_functionIdeal_iff_forall_le_orderFunction`: for `G` nonempty, `G ⊆ J_ψ`
  exactly when `ψ ≤ ord_G` on `σ`.
* `TauCeti.Toric.orderFunction_eq_of_dualSemigroup_add_eq`: the order function, restricted to `σ`,
  depends only on the fractional ideal.
* `TauCeti.Toric.orderFunction_eq_of_functionIdeal_orderFunction_eq`: a finite generating set of
  `J_{ord_H}` has order function `ord_H` on `σ`.
* `TauCeti.Toric.IsToricCone.functionIdeal_orderFunction_eq_nsmulSaturation`: `J_{ord_J} = J^sat`.
* `TauCeti.Toric.IsToricCone.exists_finset_functionIdeal_orderFunction_eq`: `J_{ord_H}` is
  coherent with order function `ord_H`.
* `TauCeti.Toric.IsToricCone.dualSemigroup_add_eq_iff`: saturated coherent fractional ideals are
  determined by their order functions.

## References

* G. Kempf, F. Knudsen, D. Mumford and B. Saint-Donat, *Toroidal embeddings I*, Lecture Notes in
  Mathematics 339, Springer (1973), Chapter I, §2, Theorem 9.
* W. Nizioł, *Toric singularities: log-blow-ups and global resolutions*, J. Algebraic Geom. 15
  (2006), Definition 3.8 and Propositions 3.7 and 3.14.
* D. Abramovich and M. Temkin, *Torification of diagonalizable group actions on toroidal
  schemes*, J. Algebra 472 (2017), §5.1.2.
-/

public section

open Pointwise

namespace TauCeti.Toric

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  (hi : IsIntegralLattice i)

/-! ### The fractional ideal of a function -/

/-- The fractional ideal `J_ψ = {m | ⟨m, x⟩ ≥ ψ(x) for all x ∈ σ}` of the dual semigroup of `σ`
cut out by a function `ψ : V → ℝ`: the integral characters whose real extensions lie above `ψ`
on `σ`. -/
def functionIdeal (σ : PointedCone ℝ V) (ψ : V → ℝ) : Set (N →+ ℤ) :=
  {m | ∀ x ∈ σ, ψ x ≤ hi.realCharacter m x}

variable {hi} {σ : PointedCone ℝ V} {ψ : V → ℝ} {m : N →+ ℤ}

@[simp]
theorem mem_functionIdeal : m ∈ functionIdeal hi σ ψ ↔ ∀ x ∈ σ, ψ x ≤ hi.realCharacter m x :=
  Iff.rfl

variable (hi σ) in
/-- The fractional ideal of the zero function is the dual semigroup. -/
@[simp]
theorem functionIdeal_zero : functionIdeal hi σ 0 = dualSemigroup hi σ := by
  ext m
  simp

/-- `J_ψ` only depends on the values of `ψ` on `σ`. -/
theorem functionIdeal_congr {ψ' : V → ℝ} (h : ∀ x ∈ σ, ψ x = ψ' x) :
    functionIdeal hi σ ψ = functionIdeal hi σ ψ' := by
  ext m
  simp only [mem_functionIdeal]
  exact forall₂_congr fun x hx ↦ by rw [h x hx]

variable (ψ) in
/-- `J_ψ + J_ψ' ⊆ J_{ψ + ψ'}`. -/
theorem functionIdeal_add_functionIdeal_subset (ψ' : V → ℝ) :
    functionIdeal hi σ ψ + functionIdeal hi σ ψ' ⊆ functionIdeal hi σ (ψ + ψ') := by
  rintro _ ⟨m, hm, m', hm', rfl⟩
  refine mem_functionIdeal.mpr fun x hx ↦ ?_
  simpa using add_le_add (hm x hx) (hm' x hx)

/-- `J_ψ` is antitone in `ψ`: if `ψ ≤ ψ'` on `σ`, then `J_ψ' ⊆ J_ψ`. -/
theorem functionIdeal_anti {ψ' : V → ℝ} (h : ∀ x ∈ σ, ψ x ≤ ψ' x) :
    functionIdeal hi σ ψ' ⊆ functionIdeal hi σ ψ :=
  fun _ hm ↦ mem_functionIdeal.mpr fun x hx ↦ (h x hx).trans (hm x hx)

variable (ψ) in
/-- `J_ψ` is a fractional ideal of the dual semigroup `P`: `P + J_ψ = J_ψ`. -/
@[simp]
theorem dualSemigroup_add_functionIdeal :
    (dualSemigroup hi σ : Set (N →+ ℤ)) + functionIdeal hi σ ψ = functionIdeal hi σ ψ := by
  refine Set.Subset.antisymm ?_ (Set.subset_add_right _ (dualSemigroup hi σ).zero_mem)
  simpa using functionIdeal_add_functionIdeal_subset (hi := hi) (σ := σ) 0 ψ

variable (ψ) in
/-- A sum of `c` elements of `J_ψ` lies in `J_{c • ψ}`. -/
theorem nsmul_functionIdeal_subset (c : ℕ) :
    c • functionIdeal hi σ ψ ⊆ functionIdeal hi σ (c • ψ) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [succ_nsmul, succ_nsmul ψ]
    exact (Set.add_subset_add_right ih).trans (functionIdeal_add_functionIdeal_subset _ _)

/-- For `c ≠ 0`, `c • m ∈ J_{c • ψ}` exactly when `m ∈ J_ψ`. -/
theorem nsmul_mem_functionIdeal_nsmul_iff {c : ℕ} (hc : c ≠ 0) :
    c • m ∈ functionIdeal hi σ (c • ψ) ↔ m ∈ functionIdeal hi σ ψ := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc
  simp only [mem_functionIdeal, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
  exact forall₂_congr fun x _ ↦ mul_le_mul_iff_of_pos_left hc'

/-- **`J_ψ` is saturated**: for `c ≠ 0`, `c • m` is a sum of `c` elements of `J_ψ` exactly when
`m ∈ J_ψ`. -/
theorem nsmul_mem_nsmul_functionIdeal_iff {c : ℕ} (hc : c ≠ 0) :
    c • m ∈ c • functionIdeal hi σ ψ ↔ m ∈ functionIdeal hi σ ψ :=
  ⟨fun h ↦ (nsmul_mem_functionIdeal_nsmul_iff hc).mp (nsmul_functionIdeal_subset ψ c h),
    Set.nsmul_mem_nsmul⟩

variable (hi σ ψ) in
/-- **`J_ψ` is saturated**, in set form: `J_ψ^sat = J_ψ`. -/
@[simp]
theorem nsmulSaturation_functionIdeal :
    (functionIdeal hi σ ψ).nsmulSaturation = functionIdeal hi σ ψ :=
  Set.Subset.antisymm (fun _ hm ↦ by
    obtain ⟨_, hc, hm⟩ := Set.mem_nsmulSaturation.mp hm
    exact (nsmul_mem_nsmul_functionIdeal_iff hc).mp hm) (Set.subset_nsmulSaturation _)

/-- **Translation of `J_ψ`**: `m + p ∈ J_{ψ + p}` exactly when `m ∈ J_ψ`. The set form
`J_{ψ + p} = J_ψ + p` is `TauCeti.Toric.functionIdeal_add_realCharacter`. -/
theorem add_mem_functionIdeal_add_realCharacter_iff {p : N →+ ℤ} :
    m + p ∈ functionIdeal hi σ (ψ + ⇑(hi.realCharacter p)) ↔ m ∈ functionIdeal hi σ ψ := by
  simp only [mem_functionIdeal, Pi.add_apply, map_add, LinearMap.add_apply, add_le_add_iff_right]

/-- **Translation of `J_ψ`**, in set form: `J_{ψ + p} = J_ψ + p` for a character `p`. -/
theorem functionIdeal_add_realCharacter (p : N →+ ℤ) :
    functionIdeal hi σ (ψ + ⇑(hi.realCharacter p)) = functionIdeal hi σ ψ + {p} := by
  ext m
  rw [Set.add_singleton, Set.image_add_right, Set.mem_preimage,
    ← add_mem_functionIdeal_add_realCharacter_iff (m := m + -p), neg_add_cancel_right]

/-- The fractional ideal of the real extension of a character `g` is the principal fractional
ideal `P + g`. -/
theorem functionIdeal_realCharacter (g : N →+ ℤ) :
    functionIdeal hi σ (hi.realCharacter g) = (dualSemigroup hi σ : Set (N →+ ℤ)) + {g} := by
  rw [← functionIdeal_zero, ← functionIdeal_add_realCharacter, zero_add]

/-! ### Order functions of coherent fractional ideals -/

/-- A nonempty finite set `G` lies in `J_ψ` exactly when `ψ ≤ ord_G` on `σ`. -/
theorem subset_functionIdeal_iff_forall_le_orderFunction {G : Finset (N →+ ℤ)}
    (hG : G.Nonempty) :
    (G : Set (N →+ ℤ)) ⊆ functionIdeal hi σ ψ ↔ ∀ x ∈ σ, ψ x ≤ orderFunction hi G x := by
  simp only [Set.subset_def, Finset.mem_coe, mem_functionIdeal, le_orderFunction_iff hG]
  exact ⟨fun h x hx g hg ↦ h g hg x hx, fun h g hg x hx ↦ h x hx g hg⟩

variable (σ) in
/-- A coherent fractional ideal `J = P + G` lies in `J_{ord_J}`. -/
theorem dualSemigroup_add_subset_functionIdeal_orderFunction (G : Finset (N →+ ℤ)) :
    (dualSemigroup hi σ : Set (N →+ ℤ)) + G ⊆ functionIdeal hi σ (orderFunction hi G) := by
  rcases G.eq_empty_or_nonempty with rfl | hG
  · simp
  exact (Set.add_subset_add_left ((subset_functionIdeal_iff_forall_le_orderFunction hG).mpr
    fun _ _ ↦ le_rfl)).trans (dualSemigroup_add_functionIdeal _).subset

/-- If every element of a nonempty finite set `H` lies in `P + G`, then `ord_G ≤ ord_H` on `σ`. -/
theorem orderFunction_le_orderFunction_of_subset_add {G H : Finset (N →+ ℤ)} (hH : H.Nonempty)
    (h : (H : Set (N →+ ℤ)) ⊆ (dualSemigroup hi σ : Set (N →+ ℤ)) + G) {x : V} (hx : x ∈ σ) :
    orderFunction hi G x ≤ orderFunction hi H x := by
  refine (le_orderFunction_iff hH).mpr fun k hk ↦ ?_
  obtain ⟨p, hp, g, hg, rfl⟩ := h hk
  have hp0 := (mem_dualSemigroup hi p).mp hp hx
  rw [map_add, LinearMap.add_apply]
  linarith [orderFunction_le (hi := hi) (Finset.mem_coe.mp hg) x]

/-- **The order function, restricted to `σ`, depends only on the fractional ideal**: if
`P + G = P + H`, then `ord_G = ord_H` on `σ`. -/
theorem orderFunction_eq_of_dualSemigroup_add_eq {G H : Finset (N →+ ℤ)}
    (h : (dualSemigroup hi σ : Set (N →+ ℤ)) + G = (dualSemigroup hi σ : Set (N →+ ℤ)) + H)
    {x : V} (hx : x ∈ σ) :
    orderFunction hi G x = orderFunction hi H x := by
  have hG : (G : Set (N →+ ℤ)) ⊆ (dualSemigroup hi σ : Set (N →+ ℤ)) + H :=
    h ▸ Set.subset_add_right _ (dualSemigroup hi σ).zero_mem
  have hH : (H : Set (N →+ ℤ)) ⊆ (dualSemigroup hi σ : Set (N →+ ℤ)) + G :=
    h.symm ▸ Set.subset_add_right _ (dualSemigroup hi σ).zero_mem
  rcases G.eq_empty_or_nonempty with rfl | hGne
  · rcases H.eq_empty_or_nonempty with rfl | hHne
    · rfl
    · simpa using (hHne.to_set.mono hH).of_add_right
  exact le_antisymm
    (orderFunction_le_orderFunction_of_subset_add
      (Finset.coe_nonempty.mp (hGne.to_set.mono hG).of_add_right) hH hx)
    (orderFunction_le_orderFunction_of_subset_add hGne hG hx)

/-- **The order function of `J_ψ` is `ψ`**: if a finite set `G` generates `J_{ord_H}` for a
finite set `H`, then `ord_G = ord_H` on `σ`. -/
theorem orderFunction_eq_of_functionIdeal_orderFunction_eq {G H : Finset (N →+ ℤ)}
    (h : functionIdeal hi σ (orderFunction hi H) = (dualSemigroup hi σ : Set (N →+ ℤ)) + G)
    {x : V} (hx : x ∈ σ) :
    orderFunction hi G x = orderFunction hi H x := by
  rcases H.eq_empty_or_nonempty with rfl | hH
  · -- `J_0 = P = P + {0}`, and `ord_{0} = 0`.
    rw [orderFunction_empty, functionIdeal_zero] at h
    have h0 := orderFunction_eq_of_dualSemigroup_add_eq (G := {0}) (H := G) (by simpa using h) hx
    rw [orderFunction_singleton, map_zero, LinearMap.zero_apply] at h0
    rw [orderFunction_empty, Pi.zero_apply, ← h0]
  have hHG : (H : Set (N →+ ℤ)) ⊆ (dualSemigroup hi σ : Set (N →+ ℤ)) + G :=
    h ▸ (Set.subset_add_right _ (dualSemigroup hi σ).zero_mem).trans
      (dualSemigroup_add_subset_functionIdeal_orderFunction σ H)
  have hG : (G : Set (N →+ ℤ)) ⊆ functionIdeal hi σ (orderFunction hi H) :=
    h ▸ Set.subset_add_right _ (dualSemigroup hi σ).zero_mem
  exact le_antisymm (orderFunction_le_orderFunction_of_subset_add hH hHG hx)
    ((subset_functionIdeal_iff_forall_le_orderFunction
      (Finset.coe_nonempty.mp (hH.to_set.mono hHG).of_add_right)).mp hG x hx)

/-! ### Toric cones: `J_{ord_J} = J^sat` -/

/-- For a toric cone, a nonempty finite set `H` of characters is carried by a translation by a
character `p` to a nonempty finite subset `G` of `P`, so that `J_{ord_G} = J_{ord_H} + p`. -/
private theorem IsToricCone.exists_finset_map_eq_add_singleton [DecidableEq (N →+ ℤ)]
    (hi : IsIntegralLattice i) (hσ : IsToricCone i σ) {H : Finset (N →+ ℤ)} (hH : H.Nonempty) :
    ∃ p : N →+ ℤ, ∃ G : Finset (dualSemigroup hi σ),
      G.map (Function.Embedding.subtype _) = H + {p} ∧ G.Nonempty ∧
      ∀ m, m + p ∈ functionIdeal hi σ (orderFunction hi (G.map (Function.Embedding.subtype _))) ↔
        m ∈ functionIdeal hi σ (orderFunction hi H) := by
  classical
  obtain ⟨p, -, hp⟩ := hσ.exists_mem_dualSemigroup_forall_add_mem hi H
  have hmap : ((H + {p}).subtype (· ∈ dualSemigroup hi σ)).map (Function.Embedding.subtype _) =
      H + {p} := Finset.subtype_map_of_mem fun x hx ↦ by
    obtain ⟨h, hh, q, hq, rfl⟩ := Finset.mem_add.mp hx
    rw [Finset.mem_singleton.mp hq]
    exact hp h hh
  refine ⟨p, _, hmap, Finset.map_nonempty.mp (hmap ▸ hH.add (Finset.singleton_nonempty p)),
    fun m ↦ ?_⟩
  rw [hmap, functionIdeal_congr (ψ' := orderFunction hi H + ⇑(hi.realCharacter p)) fun x _ ↦ by
    rw [orderFunction_add hH (Finset.singleton_nonempty p), orderFunction_singleton, Pi.add_apply]]
  exact add_mem_functionIdeal_add_realCharacter_iff

/-- For a finite subset `G` of `P`, `J_{ord_G}` lies in `P`. -/
private theorem functionIdeal_orderFunction_map_subset (G : Finset (dualSemigroup hi σ)) :
    functionIdeal hi σ (orderFunction hi (G.map (Function.Embedding.subtype _))) ⊆
      dualSemigroup hi σ := by
  rw [← functionIdeal_zero hi σ]
  refine functionIdeal_anti fun x hx ↦
    (subset_dualSemigroup_iff_forall_orderFunction_nonneg _).mp (fun y hy ↦ ?_) x hx
  obtain ⟨g, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
  exact g.property

/-- **`J_{ord_J} = J^sat`.** Let `σ` be a toric cone with dual semigroup `P` and `J = P + H` the
coherent fractional ideal generated by a nonempty finite set `H` of characters. A character `m`
satisfies `⟨m, x⟩ ≥ ord_J(x)` on `σ` exactly when `c • m ∈ cJ` for some `c ≠ 0`. -/
theorem IsToricCone.functionIdeal_orderFunction_eq_nsmulSaturation (hi : IsIntegralLattice i)
    (hσ : IsToricCone i σ) {H : Finset (N →+ ℤ)} (hH : H.Nonempty) :
    functionIdeal hi σ (orderFunction hi H) =
      ((dualSemigroup hi σ : Set (N →+ ℤ)) + H).nsmulSaturation := by
  classical
  refine Set.Subset.antisymm (fun m hm ↦ ?_) fun m hm ↦ by
    obtain ⟨c, hc, hcm⟩ := Set.mem_nsmulSaturation.mp hm
    exact (nsmul_mem_nsmul_functionIdeal_iff hc).mp
      (Set.nsmul_subset_nsmul_left (dualSemigroup_add_subset_functionIdeal_orderFunction σ H) hcm)
  -- Translate `H` into `P` by `p` and apply the saturation identity for ideals of `P`.
  obtain ⟨p, G, hmap, hG, htr⟩ := hσ.exists_finset_map_eq_add_singleton hi hH
  obtain ⟨c, hc, t, hts, htc, d, hd⟩ := Set.mem_saturatedMultiple.mp <|
    (hσ.rational.mem_saturatedMultiple_iff hG 1
      ⟨m + p, functionIdeal_orderFunction_map_subset G ((htr m).mpr hm)⟩).mpr fun x hx ↦ by
      rw [Nat.cast_one, one_mul]
      exact mem_functionIdeal.mp ((htr m).mpr hm) x hx
  -- Untranslate: `c • m = Σ_{g ∈ t} (g - p) + d` with every `g - p ∈ H` and `d ∈ P`.
  have hd' : c • m = (t.map fun g : dualSemigroup hi σ ↦ (g : N →+ ℤ) - p).sum + d := by
    have h := congrArg Subtype.val hd
    simp [Multiset.sum_map_sub, htc] at h ⊢
    grind
  have hsum :
      (t.map fun g : dualSemigroup hi σ ↦ (g : N →+ ℤ) - p).sum ∈ c • (H : Set (N →+ ℤ)) := by
    have := Set.multiset_sum_mem_multiset_sum t (fun _ ↦ (H : Set (N →+ ℤ)))
      (fun g : dualSemigroup hi σ ↦ (g : N →+ ℤ) - p) fun g hg ↦ ?_
    · simpa [htc] using this
    have hgG : (g : N →+ ℤ) ∈ H + {p} := hmap ▸ Finset.mem_map_of_mem _ (hts g hg)
    obtain ⟨h, hh, q, hq, hhg⟩ := Finset.mem_add.mp hgG
    rw [← hhg, Finset.mem_singleton.mp hq, add_sub_cancel_right]
    exact hh
  refine Set.mem_nsmulSaturation.mpr ⟨c, hc.ne', ?_⟩
  rw [hd', nsmul_add, add_comm _ (d : N →+ ℤ)]
  exact Set.add_mem_add (Set.subset_nsmul (dualSemigroup hi σ).zero_mem hc.ne' d.property) hsum

/-- **`J_ψ` is coherent with order function `ψ`.** For a toric cone `σ` with dual semigroup `P`
and the minimum `ψ = ord_H` of a finite set `H` of characters, `J_ψ = P + G` for a
nonempty finite set `G`, and `ord_G = ψ` on `σ`. -/
theorem IsToricCone.exists_finset_functionIdeal_orderFunction_eq (hi : IsIntegralLattice i)
    (hσ : IsToricCone i σ) (H : Finset (N →+ ℤ)) :
    ∃ G : Finset (N →+ ℤ), G.Nonempty ∧
      functionIdeal hi σ (orderFunction hi H) = (dualSemigroup hi σ : Set (N →+ ℤ)) + G ∧
      ∀ x ∈ σ, orderFunction hi G x = orderFunction hi H x := by
  classical
  rcases H.eq_empty_or_nonempty with rfl | hH
  · -- For `H = ∅` the order function is the junk value `0`, and `J_0 = P = P + {0}`.
    exact ⟨{0}, by simp, by simp, fun x _ ↦ by simp⟩
  -- Translating by `p`, `J_{ord_H}` becomes the ideal `J_{ord_G} = univ + G'` of `P`.
  obtain ⟨p, G, -, -, htr⟩ := hσ.exists_finset_map_eq_add_singleton hi hH
  obtain ⟨G', hG', -⟩ := hσ.rational.exists_finset_setOf_le_eq_univ_add G 1
  simp only [Nat.cast_one, one_mul] at hG'
  have heq : functionIdeal hi σ (orderFunction hi H) =
      (dualSemigroup hi σ : Set (N →+ ℤ)) +
        (G'.image fun g : dualSemigroup hi σ ↦ (g : N →+ ℤ) - p : Finset _) := by
    ext m
    refine ⟨fun hm ↦ ?_, ?_⟩
    · have hmem : (⟨m + p, functionIdeal_orderFunction_map_subset G ((htr m).mpr hm)⟩ :
          dualSemigroup hi σ) ∈ Set.univ + (G' : Set (dualSemigroup hi σ)) := by
        rw [← hG', Set.mem_ofPred_eq]
        exact mem_functionIdeal.mp ((htr m).mpr hm)
      obtain ⟨q, -, g, hg, hqg⟩ := hmem
      refine ⟨q, q.property, (g : N →+ ℤ) - p,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hg)), ?_⟩
      have h := congrArg Subtype.val hqg
      simp only [AddSubmonoid.coe_add] at h
      dsimp only
      rw [← add_sub_assoc, h, add_sub_cancel_right]
    · rintro ⟨q, hq, _, hg, rfl⟩
      obtain ⟨g, hgG', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg)
      have hgm : g ∈ {q : dualSemigroup hi σ | ∀ x ∈ σ,
          orderFunction hi (G.map (Function.Embedding.subtype _)) x ≤ hi.realCharacter q x} :=
        hG' ▸ Set.subset_add_right _ (Set.mem_univ 0) (Finset.mem_coe.mpr hgG')
      rw [← dualSemigroup_add_functionIdeal]
      refine Set.add_mem_add hq ((htr _).mp ?_)
      rw [Set.mem_ofPred_eq] at hgm
      rw [sub_add_cancel, mem_functionIdeal]
      exact hgm
  have hHG := (Set.subset_add_right _ (dualSemigroup hi σ).zero_mem).trans
    ((dualSemigroup_add_subset_functionIdeal_orderFunction σ H).trans heq.subset)
  exact ⟨_, Finset.coe_nonempty.mp (hH.to_set.mono hHG).of_add_right, heq,
    fun x hx ↦ orderFunction_eq_of_functionIdeal_orderFunction_eq heq hx⟩

/-- **Saturated coherent fractional ideals are determined by their order functions.** For a toric
cone `σ` with dual semigroup `P` and nonempty finite sets `G` and `H` of characters generating
saturated fractional ideals `P + G` and `P + H`, these agree exactly when `ord_G = ord_H` on
`σ`. -/
theorem IsToricCone.dualSemigroup_add_eq_iff (hi : IsIntegralLattice i) (hσ : IsToricCone i σ)
    {G H : Finset (N →+ ℤ)} (hG : G.Nonempty) (hH : H.Nonempty)
    (hGsat : ((dualSemigroup hi σ : Set (N →+ ℤ)) + G).nsmulSaturation ⊆
      (dualSemigroup hi σ : Set (N →+ ℤ)) + G)
    (hHsat : ((dualSemigroup hi σ : Set (N →+ ℤ)) + H).nsmulSaturation ⊆
      (dualSemigroup hi σ : Set (N →+ ℤ)) + H) :
    (dualSemigroup hi σ : Set (N →+ ℤ)) + G = (dualSemigroup hi σ : Set (N →+ ℤ)) + H ↔
      ∀ x ∈ σ, orderFunction hi G x = orderFunction hi H x := by
  refine ⟨fun h x hx ↦ orderFunction_eq_of_dualSemigroup_add_eq h hx, fun h ↦ ?_⟩
  rw [← hGsat.antisymm (Set.subset_nsmulSaturation _),
    ← hHsat.antisymm (Set.subset_nsmulSaturation _),
    ← hσ.functionIdeal_orderFunction_eq_nsmulSaturation hi hG,
    ← hσ.functionIdeal_orderFunction_eq_nsmulSaturation hi hH]
  exact functionIdeal_congr h

end TauCeti.Toric
