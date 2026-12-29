/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import TauCeti.Algebra.Module.Filtration.Splitting
public import TauCeti.LinearAlgebra.End.MonodromyFiltration.Basic
import TauCeti.Algebra.Module.Submodule.Finite

/-!
# Monodromy filtrations from a grading

Let `N` be an endomorphism of a finitely generated module `V`, for instance a finite-dimensional
vector space, and let `V = ⨁ₖ Vₖ` be an internal direct sum indexed by `ℤ` such that `N` lowers the
grading by two, `N (Vₖ) ⊆ Vₖ₋₂`. If, for every `j ≥ 0`, the power `N ^ j` maps `V_{c + j}`
isomorphically onto `V_{c - j}`, then the filtration by degrees `≤ a`,

`F a = ⨆_{k ≤ a} Vₖ`,

is the monodromy filtration of `N` centred at `c`.

This is how the monodromy filtration is computed in practice: for a Weil–Deligne representation
`(r, N)` with a geometric Frobenius `Φ`, the relation `Φ N Φ⁻¹ = q⁻¹ N` makes `N` lower the weights
of the eigenvalues of `Φ` by `2`. When the weight parts of `Φ` span `V` and `N ^ j` identifies the
parts of weight `c + j` and `c - j`, the weight decomposition of `Φ` is such a grading, and `Φ` is
pure of weight `c` on the graded pieces of the monodromy filtration of `N`; when this holds at every
geometric Frobenius lift, `(r, N)` is pure of weight `c` (Deligne, *La conjecture de Weil. II*,
§1.6).

## Main definitions

* `Module.End.IsMonodromyGrading N c G`: the family `G` is a grading of `V` lowered by two by `N`,
  such that `N ^ j` maps `G (c + j)` isomorphically onto `G (c - j)` for every `j ≥ 0`.

## Main results

* `Module.End.IsMonodromyGrading.finite_ne_bot`: a monodromy grading of a finitely generated module
  has only finitely many nonzero pieces.
* `Module.End.IsMonodromyGrading.isMonodromyFiltration`: the filtration of a monodromy grading by
  degrees `≤ a` is a monodromy filtration centred at `c`.
* `Module.End.IsMonodromyGrading.monodromyFiltration_eq_biSup_le`: the kernel-image filtration in
  degree `a` is the sum of the pieces of degree at most `c + a`.
* `Module.End.IsMonodromyGrading.isFiltrationSplitting`: a monodromy grading splits the monodromy
  filtration.
* `Module.End.IsMonodromyGrading.finrank_eq`: two monodromy gradings of the same endomorphism with
  the same centre have pieces of the same dimensions.
* `Module.End.IsMonodromyGrading.eq_bot_iff_of_add_eq` and
  `Module.End.IsMonodromyGrading.eq_bot_of_le`: the degrees of the nonzero pieces are symmetric
  about the centre and form unbroken strings with step two.
* `Module.End.IsMonodromyGrading.eq_of_isMonodromyGrading`: a grading of a nonzero space has at most
  one centre, even for two different endomorphisms.
* `Module.End.IsMonodromyGrading.eq_of_le_iSup_inf`: two monodromy gradings of the same
  endomorphism with the same centre are equal if the pieces of one are sums of their intersections
  with the pieces of the other.
* `Module.End.IsMonodromyGrading.of_surjective_of_injective`: a grading that receives a surjection
  from a monodromy grading and embeds in another one, with the same centre, is a monodromy grading.

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS **52** (1980), §1.6.
-/

public section

open Submodule

namespace Module.End

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] {N : Module.End R V} {c : ℤ}
  {G : ℤ → Submodule R V}

/-- A **monodromy grading** of an endomorphism `N`, centred at `c`: an internal direct sum
decomposition `V = ⨁ₖ G k` indexed by `ℤ` which `N` lowers by two, `N (G k) ⊆ G (k - 2)`, such that
for every `j ≥ 0` the power `N ^ j` maps `G (c + j)` isomorphically onto `G (c - j)`. For a pure
Weil–Deligne representation of weight `c`, the weight decomposition of a geometric Frobenius is such
a grading. -/
structure IsMonodromyGrading (N : Module.End R V) (c : ℤ) (G : ℤ → Submodule R V) : Prop where
  /-- The pieces decompose the space. -/
  isInternal : DirectSum.IsInternal G
  /-- The endomorphism lowers the degree by two. -/
  map_le : ∀ k, (G k).map N ≤ G (k - 2)
  /-- The power `N ^ j` maps `G (c + j)` onto `G (c - j)`. -/
  le_map_pow : ∀ j : ℕ, G (c - j) ≤ (G (c + j)).map (N ^ j)
  /-- The power `N ^ j` is injective on `G (c + j)`. -/
  disjoint_ker_pow : ∀ j : ℕ, Disjoint (G (c + j)) (LinearMap.ker (N ^ j))

/-- A monodromy grading of a finitely generated module has only finitely many nonzero pieces. -/
theorem IsMonodromyGrading.finite_ne_bot [Module.Finite R V] (h : N.IsMonodromyGrading c G) :
    {k | G k ≠ ⊥}.Finite :=
  h.isInternal.submodule_iSupIndep.finite_ne_bot_of_fg
    (h.isInternal.submodule_iSup_eq_top ▸ Module.Finite.fg_top)

/-- **The monodromy filtration of a grading.** Let `G` be a monodromy grading, centred at `c`, of an
endomorphism `N` of a finitely generated module. Then the filtration by degrees,
`a ↦ ⨆_{k ≤ a} G k`, is the monodromy filtration of `N` centred at `c`. -/
theorem IsMonodromyGrading.isMonodromyFiltration [Module.Finite R V]
    (h : N.IsMonodromyGrading c G) : N.IsMonodromyFiltration c fun a ↦ ⨆ k ≤ a, G k := by
  -- Only finitely many pieces are nonzero, so the filtration is bounded.
  have hfin := h.finite_ne_bot
  obtain ⟨hG, hmap, hsurj, hinj⟩ := h
  have hind := hG.submodule_iSupIndep
  have hsplit (a : ℤ) : ⨆ k ≤ a, G k = G a ⊔ ⨆ k ≤ a - 1, G k := by
    rw [biSup_le_eq_sup, sup_comm]
    simp only [← Int.le_sub_one_iff]
  obtain ⟨m, hm⟩ := hfin.bddBelow
  obtain ⟨M, hM⟩ := hfin.bddAbove
  -- The filtration is lowered by two steps by `N`, hence by `2 j` steps by `N ^ j`.
  have hmapF : ∀ a, (⨆ k ≤ a, G k).map N ≤ ⨆ k ≤ a - 2, G k := fun a ↦ by
    rw [map_le_iff_le_comap]
    refine iSup₂_le fun k hk ↦ map_le_iff_le_comap.1 ((hmap k).trans ?_)
    exact le_iSup₂ (f := fun k (_ : k ≤ a - 2) ↦ G k) (k - 2) (by omega)
  have hmonoF : Monotone fun a ↦ ⨆ k ≤ a, G k := fun a b hab ↦
    iSup₂_mono' fun k hk ↦ ⟨k, hk.trans hab, le_rfl⟩
  refine ⟨hmonoF, ⟨m - 1, ?_⟩, ⟨M, ?_⟩, hmapF, fun r ↦ ?_, fun r ↦ ?_⟩
  · refine eq_bot_iff.2 (iSup₂_le fun k hk ↦ ?_)
    by_contra hk'
    exact absurd (hm (show G k ≠ ⊥ from fun h ↦ hk' (h ▸ le_rfl))) (by omega)
  · refine eq_top_iff.2 (hG.submodule_iSup_eq_top.symm.le.trans (iSup_le fun k ↦ ?_))
    by_cases hk : G k = ⊥
    · exact hk ▸ bot_le
    · exact le_iSup₂ (f := fun k (_ : k ≤ M) ↦ G k) k (hM hk)
  · -- Surjectivity of `N ^ r : gr_{c + r} → gr_{c - r}`.
    refine le_antisymm (sup_le ((map_pow_le_of_map_le hmapF r _).trans
      (hmonoF (by omega))) (hmonoF (by omega))) ?_
    rw [hsplit (c - r)]
    exact sup_le_sup ((hsurj r).trans (map_mono (le_iSup₂ (f := fun k (_ : k ≤ c + r) ↦ G k)
      (c + r) le_rfl))) le_rfl
  · -- Injectivity of `N ^ r : gr_{c + r} → gr_{c - r}`.
    refine le_antisymm ?_ (le_inf (hmonoF (by omega)) (map_le_iff_le_comap.1
      ((map_pow_le_of_map_le hmapF r _).trans (hmonoF (by omega)))))
    rintro x ⟨hx, hNx⟩
    rw [SetLike.mem_coe, hsplit (c + r), mem_sup] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    rw [SetLike.mem_coe, mem_comap, map_add] at hNx
    have hNz : (N ^ r) z ∈ ⨆ k ≤ c - r - 1, G k :=
      hmonoF (by omega) (map_pow_le_of_map_le hmapF r _ (mem_map_of_mem hz))
    have hNy : (N ^ r) y ∈ G (c - r) := by
      have := map_pow_le_of_map_le hmap r (c + r) (mem_map_of_mem hy)
      rwa [show c + r - 2 * (r : ℤ) = c - r by ring] at this
    have hNy' : (N ^ r) y ∈ ⨆ k ≤ c - r - 1, G k := by
      simpa using sub_mem hNx hNz
    have hy0 : (N ^ r) y = 0 := disjoint_iff_inf_le.1
      (hind.disjoint_biSup (y := Set.Iic (c - r - 1)) (by simp)) ⟨hNy, hNy'⟩
    obtain rfl : y = 0 := (disjoint_iff_inf_le.1 (hinj r)) ⟨hy, hy0⟩
    rwa [zero_add]

/-- **The monodromy filtration of a grading**, in degree `a`. For a monodromy grading `G`, centred
at `c`, of an endomorphism `N` of a finitely generated module, the monodromy filtration of `N`,
centred at `0`, is the sum of the pieces of degree at most `c + a`. -/
theorem IsMonodromyGrading.monodromyFiltration_eq_biSup_le [Module.Finite R V]
    (h : N.IsMonodromyGrading c G) (a : ℤ) : N.monodromyFiltration a = ⨆ k ≤ c + a, G k :=
  h.isMonodromyFiltration.monodromyFiltration_eq a

/-- A monodromy grading centred at `c`, with the degree counted from `c`, splits the monodromy
filtration: `G (c + a)` is a complement of the step `a - 1` in the step `a`. -/
theorem IsMonodromyGrading.isFiltrationSplitting [Module.Finite R V]
    (h : N.IsMonodromyGrading c G) :
    TauCeti.IsFiltrationSplitting (fun a ↦ G (c + a)) N.monodromyFiltration := by
  have hsplit (a : ℤ) : N.monodromyFiltration a = G (c + a) ⊔ N.monodromyFiltration (a - 1) := by
    simp only [h.monodromyFiltration_eq_biSup_le, biSup_le_eq_sup (i := c + a), sup_comm (G _),
      ← add_sub_assoc, Int.le_sub_one_iff]
  refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩
  · rw [Submodule.restrictScalars_self, hsplit]
    exact le_sup_left
  · rw [Submodule.restrictScalars_self, Submodule.restrictScalars_self, hsplit]
  · rw [Submodule.restrictScalars_self, h.monodromyFiltration_eq_biSup_le]
    exact h.isInternal.submodule_iSupIndep.disjoint_biSup (y := Set.Iic (c + (a - 1)))
      (by simp)

/-- **The dimensions of the pieces are determined by the endomorphism.** Two monodromy gradings of
the same endomorphism with the same centre have pieces of the same rank in every degree, although
the pieces themselves may differ. -/
theorem IsMonodromyGrading.finrank_eq [Module.Finite R V] {G' : ℤ → Submodule R V}
    (h : N.IsMonodromyGrading c G) (h' : N.IsMonodromyGrading c G') (k : ℤ) :
    Module.finrank R (G k) = Module.finrank R (G' k) := by
  have key := (h.isFiltrationSplitting.comparison h'.isFiltrationSplitting (k - c)).finrank_eq
  rwa [add_sub_cancel] at key

/-- The piece of degree `c - j` of a monodromy grading is the image of the piece of degree `c + j`
under `N ^ j`. -/
theorem IsMonodromyGrading.map_pow_eq (h : N.IsMonodromyGrading c G) (j : ℕ) :
    (G (c + j)).map (N ^ j) = G (c - j) := by
  refine le_antisymm ((map_pow_le_of_map_le h.map_le j _).trans_eq ?_) (h.le_map_pow j)
  congr 1
  ring

/-- The powers `N ^ a` with `a ≤ r` are injective on the piece of degree `c + r`. -/
theorem IsMonodromyGrading.eq_zero_of_pow_apply_eq_zero (h : N.IsMonodromyGrading c G) {r a : ℕ}
    (ha : a ≤ r) {x : V} (hx : x ∈ G (c + r)) (hNx : (N ^ a) x = 0) : x = 0 :=
  disjoint_def.1 (h.disjoint_ker_pow r) x hx (LinearMap.mem_ker.2 (pow_map_zero_of_le ha hNx))

/-- The powers `N ^ a` with `a ≤ r` are injective on the piece of degree `c + r`, as a statement
about `Set.InjOn`. -/
theorem IsMonodromyGrading.injOn_pow (h : N.IsMonodromyGrading c G) {r a : ℕ} (ha : a ≤ r) :
    Set.InjOn (N ^ a) (G (c + r)) :=
  LinearMap.disjoint_ker_iff_injOn.1 <| disjoint_def.2 fun _ hx hNx ↦
    h.eq_zero_of_pow_apply_eq_zero ha hx (LinearMap.mem_ker.1 hNx)

/-- The support of a monodromy grading centred at `c` is symmetric about `c`. -/
theorem IsMonodromyGrading.eq_bot_iff_of_add_eq (h : N.IsMonodromyGrading c G) {k l : ℤ}
    (hkl : k + l = 2 * c) : G k = ⊥ ↔ G l = ⊥ := by
  have key (j : ℕ) : G (c + j) = ⊥ ↔ G (c - j) = ⊥ := by
    rw [← h.map_pow_eq, ← LinearMap.le_ker_iff_map]
    exact ⟨fun h0 ↦ h0 ▸ bot_le, (h.disjoint_ker_pow j).eq_bot_of_le⟩
  rcases le_total c k with hk | hk <;> obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hk)
  · rw [show k = c + j by omega, show l = c - j by omega, key]
  · rw [show k = c - j by omega, show l = c + j by omega, key]

/-- The support of a monodromy grading centred at `c` consists of unbroken strings: if the piece of
degree `c + r - 2 a` vanishes for some `a ≤ r`, so does the piece of degree `c + r`, because `N ^ a`
maps the latter injectively into the former. -/
theorem IsMonodromyGrading.eq_bot_of_le (h : N.IsMonodromyGrading c G) {r a : ℕ} (ha : a ≤ r)
    (hbot : G (c + r - 2 * a) = ⊥) : G (c + r) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ h.eq_zero_of_pow_apply_eq_zero ha hx ?_
  simpa [hbot] using map_pow_le_of_map_le h.map_le a _ (mem_map_of_mem hx)

/-- The inequality between the centres of two monodromy gradings with the same pieces: the
reflections in the two centres compose to a translation, which moves the largest degree of a nonzero
piece to the degree of a nonzero piece. -/
private theorem IsMonodromyGrading.le_of_isMonodromyGrading [Module.Finite R V] [Nontrivial V]
    {N' : Module.End R V} {c' : ℤ} (h : N.IsMonodromyGrading c G)
    (h' : N'.IsMonodromyGrading c' G) : c' ≤ c := by
  have hne : {k | G k ≠ ⊥}.Nonempty := by
    by_contra! hempty
    refine top_ne_bot (α := Submodule R V) ?_
    rw [← h.isInternal.submodule_iSup_eq_top, iSup_eq_bot]
    exact fun k ↦ not_not.1 (Set.eq_empty_iff_forall_notMem.1 hempty k)
  obtain ⟨M, hM⟩ := h.finite_ne_bot.exists_maximal hne
  have hM' : G (2 * c' - (2 * c - M)) ≠ ⊥ :=
    (h'.eq_bot_iff_of_add_eq (add_sub_cancel _ _)).not.1
      ((h.eq_bot_iff_of_add_eq (add_sub_cancel _ _)).not.1 hM.prop)
  by_contra! hlt
  have := hM.le_of_ge hM' (by omega)
  omega

/-- **The centre of a monodromy grading is determined by its pieces**: if a grading of a nonzero
finitely generated module is a monodromy grading of `N` centred at `c` and of `N'` centred at `c'`,
then `c = c'`. -/
theorem IsMonodromyGrading.eq_of_isMonodromyGrading [Module.Finite R V] [Nontrivial V]
    {N' : Module.End R V} {c' : ℤ} (h : N.IsMonodromyGrading c G)
    (h' : N'.IsMonodromyGrading c' G) : c = c' :=
  (h'.le_of_isMonodromyGrading h).antisymm (h.le_of_isMonodromyGrading h')

/-- **Uniqueness of a compatible monodromy grading.** Two monodromy gradings `G` and `G'` of the
same endomorphism, with the same centre, are equal if every piece of `G'` is the sum of its
intersections with the pieces of `G`. In general, monodromy gradings with the same centre determine
the same filtration, but they need not be equal. -/
theorem IsMonodromyGrading.eq_of_le_iSup_inf [Module.Finite R V] (h : N.IsMonodromyGrading c G)
    {G' : ℤ → Submodule R V} (h' : N.IsMonodromyGrading c G')
    (hle : ∀ j, G' j ≤ ⨆ k, G' j ⊓ G k) : G' = G := by
  have hF (a : ℤ) : ⨆ k ≤ a, G k = ⨆ k ≤ a, G' k := by
    simpa using (h.monodromyFiltration_eq_biSup_le (a - c)).symm.trans
      (h'.monodromyFiltration_eq_biSup_le (a - c))
  -- For `k < j` the piece `k` of one grading lies in the filtration step `k` of the other, which
  -- does not meet the piece `j` of the latter.
  have hdisj {A B : ℤ → Submodule R V} (hA : iSupIndep A) (hAB : ∀ a, ⨆ k ≤ a, A k = ⨆ k ≤ a, B k)
      {j k : ℤ} (hkj : k < j) : Disjoint (A j) (B k) :=
    (hA.disjoint_biSup (y := Set.Iic k) (by simpa using hkj)).mono_right
      ((le_iSup₂ (f := fun i (_ : i ≤ k) ↦ B i) k le_rfl).trans (hAB k).ge)
  refine (h.isInternal.submodule_iSupIndep.le_iff_eq_of_iSup_eq_top
    h'.isInternal.submodule_iSup_eq_top).1 fun j ↦ (hle j).trans (iSup_le fun k ↦ ?_)
  rcases lt_trichotomy k j with hkj | rfl | hjk
  · exact (hdisj h'.isInternal.submodule_iSupIndep (fun a ↦ (hF a).symm) hkj).le_bot.trans bot_le
  · exact inf_le_right
  · exact (hdisj h.isInternal.submodule_iSupIndep hF hjk).symm.le_bot.trans bot_le

/-- **Monodromy gradings between a quotient and a subobject.** Let `p : V₁ → V` be a surjection and
`i : V → V₂` an injection which intertwine the endomorphisms `N₁`, `N` and `N₂` and respect the
families `G₁`, `G` and `G₂`. If `G₁` and `G₂` are monodromy gradings centred at `c`, then so is `G`.
Surjectivity of `N ^ j : G (c + j) → G (c - j)` comes from `V₁` and its injectivity from `V₂`.
Neither map is enough alone: for `N₁ = E₁₂` on `R²`, graded with `N₁` lowering the degree from `1`
to `-1`, the quotient by the image of `N₁` lies in degree `1` and is not centred at `0`. -/
theorem IsMonodromyGrading.of_surjective_of_injective {V₁ V₂ : Type*} [AddCommGroup V₁]
    [Module R V₁] [AddCommGroup V₂] [Module R V₂] {N₁ : Module.End R V₁} {N₂ : Module.End R V₂}
    {G₁ : ℤ → Submodule R V₁} {G₂ : ℤ → Submodule R V₂} (h₁ : N₁.IsMonodromyGrading c G₁)
    (h₂ : N₂.IsMonodromyGrading c G₂) {p : V₁ →ₗ[R] V} (hp : Function.Surjective p)
    (hpN : p ∘ₗ N₁ = N ∘ₗ p) (hpG : ∀ k, (G₁ k).map p ≤ G k) {i : V →ₗ[R] V₂}
    (hi : Function.Injective i) (hiN : i ∘ₗ N = N₂ ∘ₗ i) (hiG : ∀ k, (G k).map i ≤ G₂ k) :
    N.IsMonodromyGrading c G := by
  have hind : iSupIndep G := fun k ↦ disjoint_def.2 fun x hx hx' ↦ hi <| by
    have hix := mem_map_of_mem (f := i) hx'
    simp only [Submodule.map_iSup] at hix
    rw [map_zero]
    exact disjoint_def.1 (h₂.isInternal.submodule_iSupIndep k) _ (hiG k (mem_map_of_mem hx))
      (iSup₂_mono (fun j _ ↦ hiG j) hix)
  have htop : ⨆ k, (G₁ k).map p = ⊤ := by
    rw [← Submodule.map_iSup, h₁.isInternal.submodule_iSup_eq_top, Submodule.map_top,
      LinearMap.range_eq_top.2 hp]
  -- The pieces of `G` are the images of those of `G₁`.
  have hG (k : ℤ) : (G₁ k).map p = G k :=
    congr_fun ((hind.le_iff_eq_of_iSup_eq_top htop).1 hpG) k
  have hpow (j : ℕ) : (N ^ j) ∘ₗ p = p ∘ₗ (N₁ ^ j) := commute_pow_left_of_commute hpN.symm j
  have hipow (j : ℕ) : (N₂ ^ j) ∘ₗ i = i ∘ₗ (N ^ j) := commute_pow_left_of_commute hiN.symm j
  refine ⟨DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind
    (by simpa only [hG] using htop), fun k ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [← hG, ← hG, ← Submodule.map_comp, ← hpN, Submodule.map_comp]
    exact Submodule.map_mono (h₁.map_le k)
  · rw [← hG, ← hG, ← Submodule.map_comp, hpow, Submodule.map_comp]
    exact Submodule.map_mono (h₁.le_map_pow j)
  · refine disjoint_def.2 fun x hx hNx ↦ hi ?_
    rw [map_zero]
    refine disjoint_def.1 (h₂.disjoint_ker_pow j) _ (hiG _ (mem_map_of_mem hx)) ?_
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, hipow, LinearMap.comp_apply,
      LinearMap.mem_ker.1 hNx, map_zero]

end Module.End
