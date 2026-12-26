/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nilpotent.Exp
public import TauCeti.LinearAlgebra.End.JordanChain.Basic
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.End.Basic
import TauCeti.LinearAlgebra.End.Prod

/-!
# The monodromy filtration of a nilpotent endomorphism

For an endomorphism `N` of a module `V`, the *monodromy filtration* is the increasing
`ℤ`-indexed filtration given by the kernel-image formula
`M a = ∑_{i - j = a} ker N ^ (i + 1) ⊓ range N ^ j` (`i, j ≥ 0`). When `N` is a nilpotent
endomorphism of a module over a ring it is the unique finite increasing filtration
with `N (M a) ⊆ M (a - 2)` for which each power `N ^ r` induces an isomorphism
`gr_r ≅ gr_{-r}` of graded pieces. On a Jordan block of length `d + 1` the chain vectors
`v, N v, …, N ^ d v` have weights `d, d - 2, …, -d`, so the filtration is centred at `0` and
differs from the kernel filtration `ker N ^ j`.

The monodromy filtration is the linear algebra behind the local monodromy of a degenerating
family: for a quasi-unipotent `ℓ`-adic representation of inertia, the logarithm `N` of the
unipotent part is nilpotent and its monodromy filtration organises the cohomology of the
generic fibre, as in the weight-monodromy conjecture and the Picard–Lefschetz formula.

The two isomorphism conditions are expressed by subobject equalities, without forming
quotients: for each `r ≥ 0`, `N ^ r (F (c + r)) ⊔ F (c - r - 1) = F (c - r)` says that the map
`gr_{c + r} → gr_{c - r}` induced by `N ^ r` is surjective, and
`F (c + r) ⊓ (N ^ r)⁻¹ (F (c - r - 1)) = F (c + r - 1)` says that it is injective.

## Main definitions and results

* `Module.End.monodromyFiltration N a`: the kernel-image formula.
* `Module.End.IsMonodromyFiltration N c F`: `F` is a finite increasing filtration, lowered by
  two steps by `N`, for which the powers of `N` induce isomorphisms between the graded pieces
  placed symmetrically about the centre `c`.
* `Module.End.IsMonodromyFiltration.unique`: over any semiring, such a filtration is unique.
* `Module.End.IsMonodromyFiltration.ker_pow_succ_le`: the kernel of `N ^ (r + 1)` lies in the step
  `c + r` of a monodromy filtration centred at `c`.
* `Module.End.IsMonodromyFiltration.monodromyFiltration_eq`: over any ring, the step `c + a` of a
  monodromy filtration centred at `c` is given by the kernel-image formula in degree `a`.
* `Module.End.IsMonodromyFiltration.isNilpotent`: an endomorphism with a monodromy filtration is
  nilpotent.
* `Module.End.map_monodromyFiltration_le_of_comp_eq`: linear maps intertwining two endomorphisms
  respect their monodromy filtrations.
* `Module.End.monodromyFiltration_prodMap`: the monodromy filtration of a product of
  endomorphisms is the product of their monodromy filtrations.
* `Module.End.map_pow_monodromyFiltration_sup`: the powers of `N` are surjective on the graded
  pieces of the kernel-image filtration, for any endomorphism of any module.
* `Module.End.JordanChainBasis.monodromyFiltration_eq_span`: in a Jordan-chain basis, the
  filtration is spanned by the chain vectors `N ^ j (head i)` of weight `len i - 1 - 2 j ≤ a`.
* `Module.End.comap_pow_monodromyFiltration` and `Module.End.monodromyFiltration_inf_comap_pow`:
  the powers of `N` are injective on these graded pieces, for any endomorphism of a module over a
  ring.
* `Module.End.isMonodromyFiltration_iff`: for a nilpotent endomorphism of a module over a ring, the
  monodromy filtrations centred at `c` are exactly the shifted kernel-image
  filtration `a ↦ monodromyFiltration N (a - c)`.
* `Module.End.exp_smul_apply_sub_mem_monodromyFiltration`: for a nilpotent `N`, the unipotent
  endomorphism `exp (c N)` acts trivially on the graded pieces of the monodromy filtration.
* `Module.End.monodromyFiltration_mul_of_isUnit_of_commute`: the monodromy filtration is unchanged
  when `N` is multiplied by a unit commuting with it, for instance by `-1`
  (`Module.End.monodromyFiltration_neg`).
* `Module.End.monodromyFiltration_conj`, `Module.End.monodromyFiltration_smul` and
  `Module.End.map_monodromyFiltration_of_conj_eq_smul`: transport under conjugation, invariance
  under nonzero scalars, and stability under automorphisms that rescale `N`, such as Frobenius
  with `N F = q F N`.

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS **52** (1980), §1.6, 1.6.1–1.6.14.
* L. Illusie, *Autour du théorème de monodromie locale*, Astérisque **223** (1994), §1.
-/

public section

open Submodule

namespace Module.End

variable {R K V W : Type*}

section Semiring

variable [Semiring R] [AddCommMonoid V] [Module R V] (N : Module.End R V)

/-- The monodromy filtration of an endomorphism `N`, centred at `0`, given by the kernel-image
formula `M a = ∑_{i - j = a} ker N ^ (i + 1) ⊓ range N ^ j` over natural numbers `i, j`. For a
nilpotent endomorphism of a module over a ring it is characterized by
`Module.End.isMonodromyFiltration_iff`. -/
noncomputable def monodromyFiltration (a : ℤ) : Submodule R V :=
  ⨆ (i : ℕ) (j : ℕ) (_ : (i : ℤ) - j = a),
    LinearMap.ker (N ^ (i + 1)) ⊓ LinearMap.range (N ^ j)

/-- The kernel-image formula defining the monodromy filtration. -/
theorem monodromyFiltration_def (a : ℤ) :
    N.monodromyFiltration a = ⨆ (i : ℕ) (j : ℕ) (_ : (i : ℤ) - j = a),
      LinearMap.ker (N ^ (i + 1)) ⊓ LinearMap.range (N ^ j) := by
  rw [monodromyFiltration]

/-- The monodromy filtration is the smallest submodule containing each
`ker N ^ (i + 1) ⊓ range N ^ j` with `i - j = a`. -/
theorem monodromyFiltration_le_iff {a : ℤ} {p : Submodule R V} :
    N.monodromyFiltration a ≤ p ↔ ∀ i j : ℕ, (i : ℤ) - j = a →
      LinearMap.ker (N ^ (i + 1)) ⊓ LinearMap.range (N ^ j) ≤ p := by
  simp only [monodromyFiltration, iSup_le_iff]

/-- Each term `ker N ^ (i + 1) ⊓ range N ^ j` lies in the step `i - j` of the monodromy
filtration. -/
theorem ker_pow_inf_range_pow_le_monodromyFiltration_of_eq {i j : ℕ} {a : ℤ}
    (h : (i : ℤ) - j = a) :
    LinearMap.ker (N ^ (i + 1)) ⊓ LinearMap.range (N ^ j) ≤ N.monodromyFiltration a :=
  (N.monodromyFiltration_le_iff.1 le_rfl) i j h

/-- The monodromy filtration is increasing. -/
theorem monodromyFiltration_mono : Monotone N.monodromyFiltration := by
  refine monotone_int_of_le_succ fun a => ?_
  rw [monodromyFiltration_le_iff]
  rintro i j rfl
  refine le_trans ?_ (N.ker_pow_inf_range_pow_le_monodromyFiltration_of_eq
    (i := i + 1) (j := j) (by push_cast; ring))
  refine inf_le_inf_right _ fun x hx => ?_
  rw [LinearMap.mem_ker] at hx ⊢
  rw [pow_succ', _root_.mul_apply_eq_comp, hx, map_zero]

/-- The term `ker N ^ (i + 1) ⊓ range N ^ j` lies in every step `a ≥ i - j` of the monodromy
filtration. -/
theorem ker_pow_inf_range_pow_le_monodromyFiltration {i j : ℕ} {a : ℤ}
    (h : (i : ℤ) - j ≤ a) :
    LinearMap.ker (N ^ (i + 1)) ⊓ LinearMap.range (N ^ j) ≤ N.monodromyFiltration a :=
  (N.ker_pow_inf_range_pow_le_monodromyFiltration_of_eq rfl).trans
    (N.monodromyFiltration_mono h)

/-- The kernel of `N ^ k` lies in the step `k - 1` of the monodromy filtration. -/
theorem ker_pow_le_monodromyFiltration (k : ℕ) :
    LinearMap.ker (N ^ k) ≤ N.monodromyFiltration (k - 1) := by
  cases k with
  | zero => simp [Module.End.one_eq_id]
  | succ k =>
    refine le_trans ?_ (N.ker_pow_inf_range_pow_le_monodromyFiltration (i := k) (j := 0)
      (by omega))
    simp [Module.End.one_eq_id]

/-- The power `N ^ k` maps `ker N ^ (i + k + 1) ⊓ range N ^ j` onto
`ker N ^ (i + 1) ⊓ range N ^ (j + k)`. -/
theorem map_pow_ker_pow_inf_range_pow (i k j : ℕ) :
    (LinearMap.ker (N ^ (i + k + 1)) ⊓ LinearMap.range (N ^ j)).map (N ^ k) =
      LinearMap.ker (N ^ (i + 1)) ⊓ LinearMap.range (N ^ (j + k)) := by
  ext z
  simp only [mem_map, mem_inf, LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · rintro ⟨_, ⟨hx, y, rfl⟩, rfl⟩
    refine ⟨?_, y, ?_⟩
    · rwa [← _root_.mul_apply_eq_comp, ← pow_add, add_right_comm]
    · rw [← _root_.mul_apply_eq_comp, ← pow_add, add_comm]
  · rintro ⟨hz, y, rfl⟩
    refine ⟨(N ^ j) y, ⟨?_, y, rfl⟩, ?_⟩
    · rw [← _root_.mul_apply_eq_comp, ← pow_add] at hz ⊢
      rwa [show i + k + 1 + j = i + 1 + (j + k) by ring]
    · rw [← _root_.mul_apply_eq_comp, ← pow_add, add_comm]

/-- If `N` lowers a `ℤ`-indexed family of submodules by two steps, the power `N ^ k` lowers it by
`2 k` steps. -/
theorem map_pow_le_of_map_le {N : Module.End R V} {F : ℤ → Submodule R V}
    (h : ∀ a, (F a).map N ≤ F (a - 2)) (k : ℕ) (a : ℤ) : (F a).map (N ^ k) ≤ F (a - 2 * k) := by
  induction k with
  | zero => simp [Module.End.one_eq_id]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_eq_comp, map_comp]
    exact (map_mono ih).trans ((h _).trans_eq (by congr 1; push_cast; ring))

/-- The endomorphism `N` lowers the monodromy filtration by two steps. -/
theorem map_monodromyFiltration_le (a : ℤ) :
    (N.monodromyFiltration a).map N ≤ N.monodromyFiltration (a - 2) := by
  rw [map_le_iff_le_comap, monodromyFiltration_le_iff]
  rintro i j rfl
  cases i with
  | zero => exact inf_le_left.trans (by simp)
  | succ i =>
    rw [← map_le_iff_le_comap]
    have h := N.map_pow_ker_pow_inf_range_pow i 1 j
    rw [pow_one] at h
    rw [h]
    exact N.ker_pow_inf_range_pow_le_monodromyFiltration_of_eq (by push_cast; ring)

/-- The power `N ^ k` lowers the monodromy filtration by `2 k` steps. -/
theorem map_pow_monodromyFiltration_le (k : ℕ) (a : ℤ) :
    (N.monodromyFiltration a).map (N ^ k) ≤ N.monodromyFiltration (a - 2 * k) :=
  map_pow_le_of_map_le N.map_monodromyFiltration_le k a

/-- If `N ^ (d + 1) = 0`, the monodromy filtration vanishes at and below `-d - 1`. -/
theorem monodromyFiltration_eq_bot_of_le {d : ℕ} (hd : N ^ (d + 1) = 0) {a : ℤ}
    (ha : a ≤ -d - 1) : N.monodromyFiltration a = ⊥ := by
  rw [eq_bot_iff, monodromyFiltration_le_iff]
  rintro i j rfl
  rw [pow_eq_zero_of_le (n := j) (by omega) hd, LinearMap.range_zero]
  exact inf_le_right

/-- If `N ^ (d + 1) = 0`, the monodromy filtration is everything at and above `d`. -/
theorem monodromyFiltration_eq_top_of_le {d : ℕ} (hd : N ^ (d + 1) = 0) {a : ℤ}
    (ha : d ≤ a) : N.monodromyFiltration a = ⊤ := by
  refine eq_top_iff.2 (le_trans ?_ (N.ker_pow_inf_range_pow_le_monodromyFiltration
    (i := d) (j := 0) (by simpa using ha)))
  simp [hd, Module.End.one_eq_id]

/-- The monodromy filtration of the zero endomorphism vanishes in negative degrees. -/
theorem monodromyFiltration_zero_eq_bot_of_neg {a : ℤ} (ha : a < 0) :
    (0 : Module.End R V).monodromyFiltration a = ⊥ :=
  monodromyFiltration_eq_bot_of_le _ (d := 0) (by simp) (by omega)

/-- The monodromy filtration of the zero endomorphism is everything in nonnegative degrees. -/
theorem monodromyFiltration_zero_eq_top_of_nonneg {a : ℤ} (ha : 0 ≤ a) :
    (0 : Module.End R V).monodromyFiltration a = ⊤ :=
  monodromyFiltration_eq_top_of_le _ (d := 0) (by simp) (by omega)

/-- **Functoriality of the monodromy filtration.** A linear map intertwining `N` with `N'` carries
each step of the monodromy filtration of `N` into the same step for `N'`. -/
theorem map_monodromyFiltration_le_of_comp_eq [AddCommMonoid W] [Module R W] {N : Module.End R V}
    {N' : Module.End R W}
    {f : V →ₗ[R] W} (hf : f ∘ₗ N = N' ∘ₗ f) (a : ℤ) :
    (N.monodromyFiltration a).map f ≤ N'.monodromyFiltration a := by
  rw [map_le_iff_le_comap, monodromyFiltration_le_iff]
  rintro i j rfl _ ⟨hx, y, rfl⟩
  refine N'.ker_pow_inf_range_pow_le_monodromyFiltration_of_eq rfl
    ⟨?_, f y, pow_apply_of_comp_eq hf j y⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, pow_apply_of_comp_eq hf, LinearMap.mem_ker.1 hx, map_zero]

/-- The monodromy filtration is unchanged when `N` is multiplied by a unit commuting with it. -/
theorem monodromyFiltration_mul_of_isUnit_of_commute {u : Module.End R V} (hu : IsUnit u)
    (h : Commute u N) : (u * N).monodromyFiltration = N.monodromyFiltration := by
  have hpow (k : ℕ) := (Module.End.isUnit_iff _).1 (hu.pow k)
  have hker (k : ℕ) : LinearMap.ker ((u * N) ^ k) = LinearMap.ker (N ^ k) := by
    rw [h.mul_pow, mul_eq_comp, LinearMap.ker_comp_of_ker_eq_bot _
      (LinearMap.ker_eq_bot_of_injective (hpow k).1)]
  have hrange (k : ℕ) : LinearMap.range ((u * N) ^ k) = LinearMap.range (N ^ k) := by
    rw [h.mul_pow, (h.pow_pow k k).eq, mul_eq_comp, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.2 (hpow k).2)]
  funext a
  simp only [monodromyFiltration_def, hker, hrange]

/-- The monodromy filtration of a componentwise product of endomorphisms is the product of the
monodromy filtrations of the factors. -/
theorem monodromyFiltration_prodMap [AddCommMonoid W] [Module R W] (N' : Module.End R W)
    (a : ℤ) :
    monodromyFiltration (N.prodMap N') a =
      (N.monodromyFiltration a).prod (N'.monodromyFiltration a) := by
  have hterm (i j : ℕ) :
      LinearMap.ker ((N.prodMap N') ^ (i + 1)) ⊓ LinearMap.range ((N.prodMap N') ^ j) =
        (LinearMap.ker (N ^ (i + 1)) ⊓ LinearMap.range (N ^ j)).prod
          (LinearMap.ker (N' ^ (i + 1)) ⊓ LinearMap.range (N' ^ j)) := by
    rw [Module.End.prodMap_pow, Module.End.prodMap_pow, LinearMap.ker_prodMap,
      LinearMap.range_prodMap, prod_inf_prod]
  refine le_antisymm ((monodromyFiltration_le_iff _).2 fun i j h ↦ ?_)
    ((prod_le_iff _ _ _).2 ⟨?_, ?_⟩)
  · rw [hterm]
    exact prod_mono (N.ker_pow_inf_range_pow_le_monodromyFiltration_of_eq h)
      (N'.ker_pow_inf_range_pow_le_monodromyFiltration_of_eq h)
  all_goals
    refine map_le_iff_le_comap.2 ((monodromyFiltration_le_iff _).2 fun i j h ↦ map_le_iff_le_comap.1
      (le_trans ?_ (ker_pow_inf_range_pow_le_monodromyFiltration_of_eq (N.prodMap N') h)))
    rw [hterm]
  · rw [map_inl]
    exact prod_mono le_rfl bot_le
  · rw [map_inr]
    exact prod_mono bot_le le_rfl

/-- The power `N ^ r` maps the step `r` of the monodromy filtration onto the step `-r`. This holds
for every endomorphism of every module. -/
theorem map_pow_monodromyFiltration (r : ℕ) :
    (N.monodromyFiltration r).map (N ^ r) = N.monodromyFiltration (-r) := by
  refine le_antisymm ((N.map_pow_monodromyFiltration_le r r).trans_eq (by congr 1; ring)) ?_
  rw [monodromyFiltration_le_iff]
  rintro i j hij
  obtain rfl : j = i + r := by omega
  rw [← N.map_pow_ker_pow_inf_range_pow]
  exact map_mono (N.ker_pow_inf_range_pow_le_monodromyFiltration_of_eq (by push_cast; ring))

/-- The map `gr_r → gr_{-r}` induced by `N ^ r` on the graded pieces of the monodromy filtration is
surjective. This holds for every endomorphism of every module. -/
theorem map_pow_monodromyFiltration_sup (r : ℕ) :
    (N.monodromyFiltration r).map (N ^ r) ⊔ N.monodromyFiltration (-r - 1) =
      N.monodromyFiltration (-r) := by
  rw [map_pow_monodromyFiltration, sup_eq_left]
  exact N.monodromyFiltration_mono (by omega)

/-- `F` is a monodromy filtration of `N` centred at `c`: a finite increasing filtration, lowered
by two steps by `N`, such that for every `r ≥ 0` the map `gr_{c + r} → gr_{c - r}` induced by
`N ^ r` is an isomorphism. Surjectivity is the equality `map_pow_sup` and injectivity the equality
`inf_comap_pow`. -/
structure IsMonodromyFiltration (c : ℤ) (F : ℤ → Submodule R V) : Prop where
  /-- The filtration is increasing. -/
  monotone : Monotone F
  /-- The filtration vanishes from some step down. -/
  exists_eq_bot : ∃ a, F a = ⊥
  /-- The filtration is everything from some step up. -/
  exists_eq_top : ∃ b, F b = ⊤
  /-- The endomorphism `N` lowers the filtration by two steps. -/
  map_le (a : ℤ) : (F a).map N ≤ F (a - 2)
  /-- The map `gr_{c + r} → gr_{c - r}` induced by `N ^ r` is surjective. -/
  map_pow_sup (r : ℕ) : (F (c + r)).map (N ^ r) ⊔ F (c - r - 1) = F (c - r)
  /-- The map `gr_{c + r} → gr_{c - r}` induced by `N ^ r` is injective. -/
  inf_comap_pow (r : ℕ) : F (c + r) ⊓ (F (c - r - 1)).comap (N ^ r) = F (c + r - 1)

namespace IsMonodromyFiltration

variable {N} {c : ℤ} {F G : ℤ → Submodule R V}

/-- A monodromy filtration is everything from `c + B` on and vanishes up to `c - B - 1`, for some
natural number `B`. -/
theorem exists_eq_top_and_eq_bot (hF : N.IsMonodromyFiltration c F) :
    ∃ B : ℕ, ∀ a : ℤ, (c + B ≤ a → F a = ⊤) ∧ (a ≤ c - B - 1 → F a = ⊥) := by
  obtain ⟨a₀, ha₀⟩ := hF.exists_eq_bot
  obtain ⟨b₀, hb₀⟩ := hF.exists_eq_top
  refine ⟨(b₀ - c).toNat + (c - a₀).toNat, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · exact eq_top_iff.2 (hb₀ ▸ hF.monotone (by omega))
  · exact eq_bot_iff.2 (ha₀ ▸ hF.monotone (by omega))

/-- If `F a ≤ F (a - 1)` in every degree `a ≠ c`, so that the only nonzero graded piece of the
monodromy filtration is `gr_c`, then the filtration jumps from `⊥` to `⊤` at the centre. -/
theorem eq_bot_and_eq_top_of_le (hF : N.IsMonodromyFiltration c F)
    (h : ∀ a, a ≠ c → F a ≤ F (a - 1)) :
    F (c - 1) = ⊥ ∧ F c = ⊤ := by
  obtain ⟨B, hB⟩ := hF.exists_eq_top_and_eq_bot
  have hup : ∀ n : ℕ, F (c + n) ≤ F c := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => exact ((h _ (by omega)).trans_eq (by push_cast; ring_nf)).trans ih
  have hdown : ∀ n : ℕ, F (c - 1) ≤ F (c - 1 - n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => exact ih.trans ((h _ (by omega)).trans_eq (by push_cast; ring_nf))
  exact ⟨eq_bot_iff.2 ((hdown B).trans_eq ((hB _).2 (by omega))),
    eq_top_iff.2 (((hB _).1 le_rfl).ge.trans (hup B))⟩

/-- The power `N ^ k` lowers a monodromy filtration by `2 k` steps. -/
theorem map_pow_le (hF : N.IsMonodromyFiltration c F) (k : ℕ) (a : ℤ) :
    (F a).map (N ^ k) ≤ F (a - 2 * k) :=
  map_pow_le_of_map_le hF.map_le k a

/-- The power `N ^ k` sends the step `a` of a monodromy filtration into every step `b` with
`a - 2 k ≤ b`. -/
theorem le_comap_pow (hF : N.IsMonodromyFiltration c F) {k : ℕ} {a b : ℤ} (h : a - 2 * k ≤ b) :
    F a ≤ (F b).comap (N ^ k) :=
  map_le_iff_le_comap.1 ((hF.map_pow_le k a).trans (hF.monotone h))

/-- The kernel of `N ^ (r + 1)` lies in the step `c + r` of a monodromy filtration, because `N ^ s`
is injective on `gr_{c + s}` for every `s > r`. -/
theorem ker_pow_succ_le (hF : N.IsMonodromyFiltration c F) (r : ℕ) :
    LinearMap.ker (N ^ (r + 1)) ≤ F (c + r) := by
  intro x hx
  have key (n : ℕ) : x ∈ F (c + (r + n : ℕ)) → x ∈ F (c + r) := by
    induction n with
    | zero => exact id
    | succ n ih =>
      refine fun hn ↦ ih ?_
      have h0 : (N ^ (r + (n + 1))) x = 0 := pow_map_zero_of_le (by omega) hx
      have := (hF.inf_comap_pow (r + (n + 1))).le ⟨hn, by simp [h0]⟩
      rwa [show c + ((r + (n + 1) : ℕ) : ℤ) - 1 = c + (r + n : ℕ) by push_cast; ring] at this
  obtain ⟨B, hB⟩ := hF.exists_eq_top_and_eq_bot
  exact key B (((hB _).1 (by push_cast; omega)).ge mem_top)

/-- The power `N ^ r` maps the step `c + r` of a monodromy filtration centred at `c` onto the step
`c - r`, not only modulo the step `c - r - 1`. -/
theorem map_pow_eq (hF : N.IsMonodromyFiltration c F) (r : ℕ) :
    (F (c + r)).map (N ^ r) = F (c - r) := by
  refine le_antisymm ((hF.map_pow_le r _).trans_eq (by congr 1; ring)) ?_
  induction r using Nat.strong_decreasing_induction with
  | base =>
    obtain ⟨B, hB⟩ := hF.exists_eq_top_and_eq_bot
    exact ⟨B, fun r hr ↦ by simp [(hB (c - r)).2 (by omega)]⟩
  | step r ih =>
    -- `F (c - r - 1) = N ^ (r + 1) (F (c + r + 1))`, and `N` maps `F (c + r + 1)` into `F (c + r)`.
    rw [← hF.map_pow_sup r]
    refine sup_le le_rfl ?_
    rw [show c - r - 1 = c - (r + 1 : ℕ) by push_cast; ring]
    refine (ih (r + 1) r.lt_succ_self).trans ?_
    rw [pow_succ, Module.End.mul_eq_comp, map_comp]
    exact map_mono ((hF.map_le _).trans (hF.monotone (by push_cast; omega)))

/-- An endomorphism with a monodromy filtration is nilpotent: a power of `N` lowers the step
where the filtration is everything to a step where it vanishes. -/
theorem isNilpotent (hF : N.IsMonodromyFiltration c F) : IsNilpotent N := by
  obtain ⟨a, ha⟩ := hF.exists_eq_bot
  obtain ⟨b, hb⟩ := hF.exists_eq_top
  refine ⟨(b - a).toNat, LinearMap.range_eq_bot.1 (eq_bot_iff.2 ?_)⟩
  rw [← Submodule.map_top, ← hb, ← ha]
  exact (hF.map_pow_le _ b).trans (hF.monotone (by omega))

/-- A monodromy filtration of `N` centred at `c` is unique. -/
theorem unique (hF : N.IsMonodromyFiltration c F) (hG : N.IsMonodromyFiltration c G) :
    F = G := by
  obtain ⟨B₁, hB₁⟩ := hF.exists_eq_top_and_eq_bot
  obtain ⟨B₂, hB₂⟩ := hG.exists_eq_top_and_eq_bot
  set B := max B₁ B₂
  have hB : ∀ a : ℤ, (c + B ≤ a → F a = ⊤ ∧ G a = ⊤) ∧ (a ≤ c - B - 1 → F a = ⊥ ∧ G a = ⊥) :=
    fun a => ⟨fun ha => ⟨(hB₁ a).1 (by omega), (hB₂ a).1 (by omega)⟩,
      fun ha => ⟨(hB₁ a).2 (by omega), (hB₂ a).2 (by omega)⟩⟩
  -- The pairs `(F (c + n), F (c - n - 1))` and `(G (c + n), G (c - n - 1))` agree for `n ≤ B`,
  -- by descending induction on `n`.
  have key : ∀ k n : ℕ, n + k = B → F (c + n) = G (c + n) ∧ F (c - n - 1) = G (c - n - 1) := by
    intro k
    induction k with
    | zero =>
      intro n hn
      exact ⟨((hB _).1 (by omega)).1.trans ((hB _).1 (by omega)).2.symm,
        ((hB _).2 (by omega)).1.trans ((hB _).2 (by omega)).2.symm⟩
    | succ k ih =>
      intro n hn
      obtain ⟨h₁, h₂⟩ := ih (n + 1) (by omega)
      have e₁ : c + n = c + (n + 1 : ℕ) - 1 := by push_cast; ring
      have e₂ : c - n - 1 = c - (n + 1 : ℕ) := by push_cast; ring
      refine ⟨?_, ?_⟩
      · rw [e₁, ← hF.inf_comap_pow, ← hG.inf_comap_pow, h₁, h₂]
      · rw [e₂, ← hF.map_pow_sup, ← hG.map_pow_sup, h₁, h₂]
  funext a
  rcases le_or_gt c a with h | h
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, a = c + n := ⟨(a - c).toNat, by omega⟩
    rcases le_or_gt n B with hn | hn
    · exact (key (B - n) n (by omega)).1
    · exact ((hB _).1 (by omega)).1.trans ((hB _).1 (by omega)).2.symm
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, a = c - n - 1 := ⟨(c - a - 1).toNat, by omega⟩
    rcases le_or_gt n B with hn | hn
    · exact (key (B - n) n (by omega)).2
    · exact ((hB _).2 (by omega)).1.trans ((hB _).2 (by omega)).2.symm

end IsMonodromyFiltration

/-- The step `r - 1` of the monodromy filtration is contained in the set of vectors of the step
`r` sent by `N ^ r` into the step `-r - 1`. This is the inclusion that holds for every
endomorphism; the reverse inclusion, injectivity of `gr_r → gr_{-r}`, is
`Module.End.monodromyFiltration_inf_comap_pow`, over a ring. -/
theorem monodromyFiltration_le_inf_comap_pow (r : ℕ) :
    N.monodromyFiltration (r - 1) ≤
      N.monodromyFiltration r ⊓ (N.monodromyFiltration (-r - 1)).comap (N ^ r) :=
  le_inf (N.monodromyFiltration_mono (by omega)) (map_le_iff_le_comap.1
    ((N.map_pow_monodromyFiltration_le r _).trans_eq (by congr 1; ring)))

end Semiring

section Ring

variable [Ring R] [AddCommGroup V] [Module R V] {N : Module.End R V} {c : ℤ} {F : ℤ → Submodule R V}

/-- **The kernel-image formula for a monodromy filtration.** Over any ring, a monodromy filtration
of `N` centred at `c` is the kernel-image filtration of `N` shifted to `c`. For a nilpotent
endomorphism the shifted kernel-image filtration is conversely a monodromy filtration
(`Module.End.isMonodromyFiltration_iff`). -/
theorem IsMonodromyFiltration.monodromyFiltration_eq (hF : N.IsMonodromyFiltration c F) (a : ℤ) :
    N.monodromyFiltration a = F (c + a) := by
  refine le_antisymm (N.monodromyFiltration_le_iff.2 ?_) ?_
  · rintro i j rfl _ ⟨hx, y, rfl⟩
    have hy : y ∈ LinearMap.ker (N ^ (i + j + 1)) := by
      rwa [SetLike.mem_coe, LinearMap.mem_ker, ← _root_.mul_apply_eq_comp, ← pow_add,
        add_right_comm] at hx
    exact hF.le_comap_pow (by push_cast; omega) (hF.ker_pow_succ_le (i + j) hy)
  -- Above the centre, `F (c + r) ⊆ N (F (c + r + 2)) + ker N ^ (r + 1)`; use descending induction.
  have hup (r : ℕ) : F (c + r) ≤ N.monodromyFiltration r := by
    induction r using Nat.strong_decreasing_induction with
    | base =>
      obtain ⟨d, hd⟩ := hF.isNilpotent
      exact ⟨d, fun r hr ↦ le_top.trans_eq (N.monodromyFiltration_eq_top_of_le
        (pow_eq_zero_of_le d.le_succ hd) (by omega)).symm⟩
    | step r ih =>
      intro x hx
      have hx' : (N ^ (r + 1)) x ∈ F (c - (r + 2 : ℕ)) :=
        hF.le_comap_pow (by push_cast; omega) hx
      rw [← hF.map_pow_eq] at hx'
      obtain ⟨z, hz, hzx⟩ := hx'
      have hNz : N z ∈ N.monodromyFiltration r := by
        simpa using N.map_monodromyFiltration_le _ (mem_map_of_mem (ih (r + 2) (by omega) hz))
      have hker : x - N z ∈ LinearMap.ker (N ^ (r + 1)) := by
        rw [LinearMap.mem_ker, map_sub, ← hzx, pow_succ N (r + 1), _root_.mul_apply_eq_comp,
          sub_self]
      rw [← sub_add_cancel x (N z)]
      exact add_mem (by simpa using N.ker_pow_le_monodromyFiltration (r + 1) hker) hNz
  rcases le_total 0 a with ha | ha
  · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    exact hup r
  · obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 ha)
    rw [show c + a = c - r by omega, ← hF.map_pow_eq]
    exact (map_mono (hup r)).trans ((N.map_pow_monodromyFiltration_le r _).trans_eq
      (by congr 1; omega))

variable (N) in
/-- The step `r - 1` of the monodromy filtration consists of the vectors that `N ^ r` sends into the
step `-r - 1`. This holds for every endomorphism of every module over a ring. -/
theorem comap_pow_monodromyFiltration (r : ℕ) :
    (N.monodromyFiltration (-r - 1)).comap (N ^ r) = N.monodromyFiltration (r - 1) := by
  refine le_antisymm (fun x hx ↦ ?_) ((N.monodromyFiltration_le_inf_comap_pow r).trans inf_le_right)
  -- `N ^ r x = N ^ (r + 1) y` with `y` in the step `r + 1`, so `x - N y` lies in `ker N ^ r`.
  rw [mem_comap, show (-r - 1 : ℤ) = -(r + 1 : ℕ) by push_cast; ring,
    ← map_pow_monodromyFiltration] at hx
  obtain ⟨y, hy, hyx⟩ := hx
  have hNy : N y ∈ N.monodromyFiltration (r - 1) := by
    have h := N.map_monodromyFiltration_le _ (mem_map_of_mem hy)
    rwa [show ((r + 1 : ℕ) - 2 : ℤ) = r - 1 by push_cast; ring] at h
  have hker : x - N y ∈ LinearMap.ker (N ^ r) := by
    rw [LinearMap.mem_ker, map_sub, ← hyx, pow_succ, _root_.mul_apply_eq_comp, sub_self]
  simpa using add_mem (N.ker_pow_le_monodromyFiltration r hker) hNy

variable (N) in
/-- The map `gr_r → gr_{-r}` induced by `N ^ r` on the graded pieces of the monodromy filtration is
injective. This holds for every endomorphism of every module over a ring. -/
theorem monodromyFiltration_inf_comap_pow (r : ℕ) :
    N.monodromyFiltration r ⊓ (N.monodromyFiltration (-r - 1)).comap (N ^ r) =
      N.monodromyFiltration (r - 1) := by
  rw [comap_pow_monodromyFiltration, inf_eq_right]
  exact N.monodromyFiltration_mono (by omega)

/-- For a nilpotent endomorphism of a module over a ring, the kernel-image filtration shifted to the
centre `c` is a monodromy filtration centred at `c`. -/
theorem isMonodromyFiltration_monodromyFiltration (hN : IsNilpotent N) (c : ℤ) :
    N.IsMonodromyFiltration c fun a => N.monodromyFiltration (a - c) := by
  obtain ⟨n, hn⟩ := hN
  have hn' : N ^ (n + 1) = 0 := pow_eq_zero_of_le (Nat.le_succ n) hn
  refine ⟨fun a b hab => N.monodromyFiltration_mono (by omega),
    ⟨c - n - 1, N.monodromyFiltration_eq_bot_of_le hn' (by omega)⟩,
    ⟨c + n, N.monodromyFiltration_eq_top_of_le hn' (by omega)⟩,
    fun a => (N.map_monodromyFiltration_le _).trans_eq (by congr 1; ring),
    fun r => ?_, fun r => ?_⟩
  · rw [show c + (r : ℤ) - c = r by ring, show c - r - 1 - c = -r - 1 by ring,
      show c - r - c = -r by ring]
    exact N.map_pow_monodromyFiltration_sup r
  · rw [show c + (r : ℤ) - c = r by ring, show c - r - 1 - c = -r - 1 by ring,
      show c + r - 1 - c = r - 1 by ring]
    exact N.monodromyFiltration_inf_comap_pow r

/-- For a nilpotent endomorphism of a module over a ring, the kernel-image filtration is a monodromy
filtration centred at `0`. -/
theorem isMonodromyFiltration_zero_monodromyFiltration (hN : IsNilpotent N) :
    N.IsMonodromyFiltration 0 N.monodromyFiltration := by
  simpa using isMonodromyFiltration_monodromyFiltration hN 0

/-- For a nilpotent endomorphism of a module over a ring, the monodromy filtration centred at `c`
exists and is unique: it is the kernel-image filtration shifted to `c`. -/
theorem isMonodromyFiltration_iff (hN : IsNilpotent N) :
    N.IsMonodromyFiltration c F ↔ F = fun a => N.monodromyFiltration (a - c) :=
  ⟨fun hF => hF.unique (isMonodromyFiltration_monodromyFiltration hN c),
    fun h => h ▸ isMonodromyFiltration_monodromyFiltration hN c⟩

end Ring

section CommSemiring

variable [CommSemiring R] [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
  (N : Module.End R V)

/-- Conjugation by a linear equivalence transports the monodromy filtration. -/
@[simp]
theorem monodromyFiltration_conj (e : V ≃ₗ[R] W) (a : ℤ) :
    (e.conj N).monodromyFiltration a = (N.monodromyFiltration a).map (e : V →ₗ[R] W) := by
  simp only [monodromyFiltration_def, Submodule.map_iSup, Submodule.map_inf _ e.injective,
    ← LinearEquiv.conj_pow, LinearEquiv.ker_conj, LinearEquiv.range_conj]

end CommSemiring

section Semifield

variable [Semifield K] [AddCommMonoid V] [Module K V] (N : Module.End K V)

/-- The monodromy filtration is unchanged when `N` is multiplied by a nonzero scalar. -/
@[simp]
theorem monodromyFiltration_smul {c : K} (hc : c ≠ 0) :
    (c • N).monodromyFiltration = N.monodromyFiltration := by
  rw [Algebra.smul_def]
  exact N.monodromyFiltration_mul_of_isUnit_of_commute ((IsUnit.mk0 c hc).map _)
    (Algebra.commute_algebraMap_left c N)

/-- An automorphism `e` rescaling `N` by a nonzero scalar, `e N e⁻¹ = c N`, preserves each step
of the monodromy filtration. For instance a Frobenius `F` with `N F = q F N` preserves it. -/
theorem map_monodromyFiltration_of_conj_eq_smul (e : V ≃ₗ[K] V) {c : K} (hc : c ≠ 0)
    (h : e.conj N = c • N) (a : ℤ) :
    (N.monodromyFiltration a).map (e : V →ₗ[K] V) = N.monodromyFiltration a := by
  rw [← monodromyFiltration_conj, h, monodromyFiltration_smul N hc]

end Semifield

section Neg

variable [Ring R] [AddCommGroup V] [Module R V] (N : Module.End R V)

/-- An endomorphism and its negative have the same monodromy filtration. -/
@[simp]
theorem monodromyFiltration_neg : (-N).monodromyFiltration = N.monodromyFiltration := by
  simpa using N.monodromyFiltration_mul_of_isUnit_of_commute isUnit_one.neg
    (Commute.neg_one_left N)

end Neg

section Exp

variable [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [Module ℚ V]
  (N : Module.End R V)

/-- For a nilpotent `N` and a scalar `c`, the unipotent endomorphism `exp (c N)` acts trivially on
the graded pieces of the monodromy filtration of `N`: it moves each vector of the step `a` by an
element of the step `a - 1`, since every power `(c N) ^ (i + 1)` lowers the filtration by
`2 (i + 1)` steps. -/
theorem exp_smul_apply_sub_mem_monodromyFiltration (hN : IsNilpotent N) (c : R) {a : ℤ} {x : V}
    (hx : x ∈ N.monodromyFiltration a) :
    IsNilpotent.exp (c • N) x - x ∈ N.monodromyFiltration (a - 1) := by
  obtain ⟨n, hn⟩ := hN.smul c
  rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le n.le_succ hn), Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, LinearMap.add_apply,
    one_apply_eq_self, add_sub_cancel_right, LinearMap.sum_apply, LinearMap.smul_apply, smul_pow]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  -- The rational coefficient acts through `R`, so the `R`-submodule is stable under it.
  rw [← algebraMap_smul R]
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (N.monodromyFiltration_mono ?_
    (N.map_pow_monodromyFiltration_le (i + 1) a ⟨x, hx, rfl⟩)))
  push_cast
  lia

end Exp

namespace JordanChainBasis

section Semiring

variable [Semiring K] [AddCommMonoid V] [Module K V] {N : Module.End K V} {ι : Type*}

/-- In a Jordan-chain basis, the monodromy filtration is spanned by the chain vectors
`N ^ j (head i)` whose weight `len i - 1 - 2 j` is at most `a`. So a chain of length `d + 1`
contributes one vector in each weight `d, d - 2, …, -d`. -/
theorem monodromyFiltration_eq_span (c : N.JordanChainBasis ι) (a : ℤ) :
    N.monodromyFiltration a =
      span K (c.basis '' {p | (c.len p.1 : ℤ) - 1 - 2 * (p.2 : ℕ) ≤ a}) := by
  refine le_antisymm ?_ (span_le.2 ?_)
  · rw [monodromyFiltration_le_iff]
    rintro i j rfl x ⟨hx, y, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hx
    rw [Basis.mem_span_image]
    rintro ⟨k, l⟩ hp
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hp
    -- A coordinate of a vector of `range N ^ j` has depth at least `j`.
    have hl : j ≤ (l : ℕ) := by
      by_contra! hl
      have := LinearMap.congr_fun (c.basis_coord_comp_pow_eq_zero (p := ⟨k, l⟩) hl) y
      rw [LinearMap.comp_apply, Basis.coord_apply] at this
      exact hp this
    -- A coordinate of a vector killed by `N ^ (i + 1)` has depth at least `len k - i - 1`.
    have hlen : c.len k ≤ l + (i + 1) := by
      by_contra! hlen
      have := c.basis_repr_pow_apply (i + 1) ((N ^ j) y) k l hlen
      rw [hx, map_zero, FunLike.coe_zero, Pi.zero_apply] at this
      exact hp this.symm
    simp only [Set.mem_ofPred_eq]
    omega
  · rintro _ ⟨⟨i, j⟩, hp, rfl⟩
    simp only [Set.mem_ofPred_eq] at hp
    refine N.ker_pow_inf_range_pow_le_monodromyFiltration (i := c.len i - 1 - j) (j := j)
      (by omega) ⟨?_, c.head i, (c.basis_apply ⟨i, j⟩).symm⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, c.basis_apply, ← _root_.mul_apply_eq_comp, ← pow_add]
    exact pow_map_zero_of_le (by dsimp only; omega) (c.pow_len_apply_head i)

end Semiring

end JordanChainBasis

end Module.End
