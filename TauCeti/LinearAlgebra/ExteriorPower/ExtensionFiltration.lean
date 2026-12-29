/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.LinearAlgebra.ExteriorPower.Prod.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.Alternating.Conormal.Basic
import TauCeti.LinearAlgebra.ExteriorPower.TensorProduct
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.LinearAlgebra.Submodule.Quotient

/-!
# The exterior-power extension filtration

For a submodule `N` of a module `M` over a commutative ring, the `n`th exterior power of `M`
carries a decreasing filtration `Fⁱ ⋀ⁿ M`, `i = 0, …, n + 1`: the submodule spanned by the wedges
`v₁ ∧ ⋯ ∧ vₙ` with at least `i` factors in `N`. For a short exact sequence `0 → P' → P → P'' → 0`
with `N` the image of `P'`, this is the exterior-power extension filtration of Serre. When `P''` is
projective its graded pieces are `⋀ⁱ P' ⊗ ⋀ⁿ⁻ⁱ P''`, which is the module-level form of the sum
formula `λⁿ[P] = ∑ᵢ λⁱ[P'] λⁿ⁻ⁱ[P'']`.

The filtration is the image of the wedge product: for every linear map `f : M' → M`,
`Fⁱ ⋀ⁱ⁺ʲ M` for `N = range f` is the image of `⋀ⁱ M' ⊗ ⋀ʲ M → ⋀ⁱ⁺ʲ M`, `a ⊗ b ↦ f a ∧ b`.
It starts at `F⁰ = ⋀ⁿ M`, ends at `Fⁿ⁺¹ = 0`, is natural in `(M, N)`, and is multiplicative:
`Fᵏ ∧ Fˡ ⊆ Fᵏ⁺ˡ`.

For the split sequence `0 → M → M × N → N → 0`, the filtration defined by the first factor
corresponds, under the exterior sum comparison `⋀ⁿ (M × N) ≃ ⨁ᵢ ⋀ⁱ M ⊗ ⋀ⁿ⁻ⁱ N`, to the
summands of index at least `i`. Consequently the `i`th component of this comparison maps `Fⁱ`
onto `⋀ⁱ M ⊗ ⋀ⁿ⁻ⁱ N` with kernel `Fⁱ⁺¹`.

For a surjection `g : M → M''`, the kernel of `⋀ⁿ g` is `F¹ ⋀ⁿ M` for `N = ker g`. Hence an exact
sequence `M' → M → M'' → 0` has a canonical map `⋀ⁱ M' ⊗ ⋀ʲ M'' → ⋀ⁱ⁺ʲ M ⧸ Fⁱ⁺¹`,
`a ⊗ g b ↦ f a ∧ b`, onto the image of `Fⁱ`. It is defined without a splitting and is natural in
morphisms of exact sequences, so it commutes with every automorphism of the sequence, for instance
with a group action that has no equivariant splitting. When `M' → M` is injective and `M''` is
projective the sequence splits, and the ordered split comparison shows that the canonical map is
injective: it identifies `⋀ⁱ M' ⊗ ⋀ʲ M''` with the graded piece `Fⁱ / Fⁱ⁺¹`.

## Main declarations

* `Submodule.exteriorPowerFiltration N n i`: the submodule `Fⁱ ⋀ⁿ M` spanned by the wedges with at
  least `i` factors in `N`.
* `Submodule.exteriorPowerFiltration_zero`, `Submodule.exteriorPowerFiltration_antitone` and
  `Submodule.exteriorPowerFiltration_eq_bot_of_lt`: `F⁰ = ⋀ⁿ M`, the filtration decreases, and
  `Fⁱ = 0` for `i > n`.
* `LinearMap.exteriorPowerWedge f i j`: the wedge product `⋀ⁱ M' ⊗ ⋀ʲ M → ⋀ⁱ⁺ʲ M`,
  `a ⊗ b ↦ f a ∧ b`, along a linear map `f : M' → M`; on pure wedges it is the wedge of the
  concatenated family (`LinearMap.exteriorPowerWedge_tmul_ιMulti`).
* `Submodule.exteriorPowerFiltration_range_eq_range`: `Fⁱ ⋀ⁱ⁺ʲ M` for `N = range f` is the range
  of `f.exteriorPowerWedge i j`.
* `Submodule.map_exteriorPowerFiltration_le`: naturality in `(M, N)`.
* `LinearMap.map_mem_exteriorPowerFiltration_range`: `⋀ⁱ f` maps into `Fⁱ ⋀ⁱ M` for `N = range f`.
* `Submodule.wedge_mem_exteriorPowerFiltration` and
  `Submodule.mem_exteriorPowerFiltration_of_coe_eq_mul`: multiplicativity, `Fᵏ ∧ Fˡ ⊆ Fᵏ⁺ˡ`.
* `TauCeti.exteriorPower.mem_exteriorPowerFiltration_range_inl_iff`: the ordered split comparison:
  for the first factor of `M × N`, `x ∈ Fⁱ` exactly when the components of
  `prodEquivTensor x` of index below `i` vanish.
* `TauCeti.exteriorPower.prodFiltrationComponent`, with `prodFiltrationComponent_surjective` and
  `ker_prodFiltrationComponent`: the `i`th component of the exterior sum comparison maps `Fⁱ`
  onto `⋀ⁱ M ⊗ ⋀ⁿ⁻ⁱ N` with kernel `Fⁱ⁺¹`.
* `TauCeti.exteriorPower.ker_map_of_surjective`: for surjective `g`, the kernel of `⋀ⁿ g` is `F¹`
  for `N = ker g`.
* `Function.Exact.exteriorPowerGradedMap`, with `range_exteriorPowerGradedMap` and
  `mapQ_comp_exteriorPowerGradedMap`: the canonical map `⋀ⁱ M' ⊗ ⋀ʲ M'' → ⋀ⁱ⁺ʲ M ⧸ Fⁱ⁺¹` of an
  exact sequence `M' → M → M'' → 0`, its range `Fⁱ / Fⁱ⁺¹` and its naturality.
* `Function.Exact.exteriorPowerGradedEquiv` and `Function.Exact.exteriorPowerGradedComponent`: for
  a short exact sequence with `M''` projective, the canonical isomorphism of `⋀ⁱ M' ⊗ ⋀ʲ M''` with
  `Fⁱ / Fⁱ⁺¹`, and the surjection `Fⁱ → ⋀ⁱ M' ⊗ ⋀ʲ M''` with kernel `Fⁱ⁺¹`.
* `Function.Exact.exteriorPowerWedge_surjective`: for an exact sequence `M' → M → M'' → 0` with
  `⋀ʳ⁺¹ M'' = 0`, the wedge product `⋀ⁿ M' ⊗ ⋀ʳ M → ⋀ⁿ⁺ʳ M` is surjective.
* `TauCeti.exteriorPower.map_eq_id_of_exact_of_surjective`: for an exact sequence `M → N → P → 0`
  with first map `f`, such that `⋀ⁿ⁺¹ f = 0` and `⋀ʳ⁺¹ P = 0`, an endomorphism of `N` that fixes the
  image of `f` pointwise and induces the identity of `P` acts as the identity on `⋀ⁿ⁺ʳ N`.

## References

* J.-P. Serre, *Groupes de Grothendieck des schémas en groupes réductifs déployés*,
  Publ. Math. IHÉS 34 (1968), §3.7.
* C. A. Weibel, *The K-book: an introduction to algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society, 2013, Chapter II, Example 4.1.2.
-/

public section

noncomputable section

open scoped TensorProduct DirectSum

namespace LinearMap

variable {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M']

/-- The wedge product `⋀ⁱ M' ⊗ ⋀ʲ M → ⋀ⁱ⁺ʲ M`, `a ⊗ b ↦ f a ∧ b`, along a linear map
`f : M' → M`. Its range is the `i`th step of the extension filtration of `range f`
(`Submodule.exteriorPowerFiltration_range_eq_range`). -/
def exteriorPowerWedge (f : M' →ₗ[R] M) (i j : ℕ) :
    ⋀[R]^i M' ⊗[R] ⋀[R]^j M →ₗ[R] ⋀[R]^(i + j) M :=
  TensorProduct.lift ((exteriorPower.wedge R M i j).compl₁₂ (exteriorPower.map i f) LinearMap.id)

/-- `f.exteriorPowerWedge i j` sends `a ⊗ b` to the product of `f a` and `b` in `⋀ M`. -/
@[simp]
theorem coe_exteriorPowerWedge_tmul (f : M' →ₗ[R] M) (i j : ℕ) (a : ⋀[R]^i M') (b : ⋀[R]^j M) :
    (f.exteriorPowerWedge i j (a ⊗ₜ b) : ExteriorAlgebra R M) = ExteriorAlgebra.map f a * b := by
  simp [exteriorPowerWedge]

/-- On pure wedges, `f.exteriorPowerWedge i j` concatenates the image under `f` of the first family
with the second family. -/
@[simp]
theorem exteriorPowerWedge_tmul_ιMulti (f : M' →ₗ[R] M) (i j : ℕ) (v : Fin i → M')
    (w : Fin j → M) :
    f.exteriorPowerWedge i j (exteriorPower.ιMulti R i v ⊗ₜ exteriorPower.ιMulti R j w) =
      exteriorPower.ιMulti R (i + j) (Fin.append (f ∘ v) w) :=
  Subtype.ext (by simp [← ExteriorAlgebra.ιMulti_mul_ιMulti])

/-- Naturality of the wedge product: for a commuting square `β ∘ f₁ = f₂ ∘ α`, the exterior power
of `β` intertwines `f₁.exteriorPowerWedge i j` and `f₂.exteriorPowerWedge i j`. -/
theorem map_comp_exteriorPowerWedge {M₂ M₂' : Type*} [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₂'] [Module R M₂'] {f₁ : M' →ₗ[R] M} {f₂ : M₂' →ₗ[R] M₂} {α : M' →ₗ[R] M₂'}
    {β : M →ₗ[R] M₂} (h : β ∘ₗ f₁ = f₂ ∘ₗ α) (i j : ℕ) :
    exteriorPower.map (i + j) β ∘ₗ f₁.exteriorPowerWedge i j =
      f₂.exteriorPowerWedge i j ∘ₗ
        TensorProduct.map (exteriorPower.map i α) (exteriorPower.map j β) := by
  refine TensorProduct.ext' fun a b ↦ ?_
  simp only [exteriorPowerWedge, LinearMap.comp_apply, TensorProduct.map_tmul,
    TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.id_apply,
    ← exteriorPower.wedge_map_apply, ← LinearMap.comp_apply (exteriorPower.map i _),
    ← exteriorPower.map_comp, h]

end LinearMap

namespace Submodule

variable {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M']

variable (N : Submodule R M)

/-- The exterior-power extension filtration `Fⁱ ⋀ⁿ M` of a submodule `N`: the submodule of `⋀ⁿ M`
spanned by the wedges `v₁ ∧ ⋯ ∧ vₙ` with at least `i` factors in `N`. It is decreasing in `i`
(`exteriorPowerFiltration_antitone`), starts at `F⁰ = ⋀ⁿ M` and vanishes for `i > n`. For
`N = range f`, `Fⁱ ⋀ⁱ⁺ʲ M` is the image of the wedge product `⋀ⁱ M' ⊗ ⋀ʲ M → ⋀ⁱ⁺ʲ M`
(`exteriorPowerFiltration_range_eq_range`). -/
def exteriorPowerFiltration (n i : ℕ) : Submodule R (⋀[R]^n M) :=
  span R (exteriorPower.ιMulti R n '' {v | ∃ s : Finset (Fin n), i ≤ s.card ∧ ∀ k ∈ s, v k ∈ N})

variable {N}

/-- A wedge of `n` vectors at least `i` of which lie in `N` belongs to `Fⁱ ⋀ⁿ M`. -/
theorem ιMulti_mem_exteriorPowerFiltration {n i : ℕ} {v : Fin n → M} {s : Finset (Fin n)}
    (hs : i ≤ s.card) (hv : ∀ k ∈ s, v k ∈ N) :
    exteriorPower.ιMulti R n v ∈ N.exteriorPowerFiltration n i :=
  subset_span ⟨v, ⟨s, hs, hv⟩, rfl⟩

/-- A submodule of `⋀ⁿ M` contains `Fⁱ ⋀ⁿ M` as soon as it contains every wedge of `n` vectors at
least `i` of which lie in `N`. -/
theorem exteriorPowerFiltration_le_iff {n i : ℕ} {P : Submodule R (⋀[R]^n M)} :
    N.exteriorPowerFiltration n i ≤ P ↔ ∀ (v : Fin n → M) (s : Finset (Fin n)),
      i ≤ s.card → (∀ k ∈ s, v k ∈ N) → exteriorPower.ιMulti R n v ∈ P := by
  refine ⟨fun h v s hs hv ↦ h (ιMulti_mem_exteriorPowerFiltration hs hv), fun h ↦ ?_⟩
  rw [exteriorPowerFiltration, span_le]
  rintro - ⟨v, ⟨s, hs, hv⟩, rfl⟩
  exact h v s hs hv

variable (N)

/-- The extension filtration starts at the whole exterior power: `F⁰ ⋀ⁿ M = ⋀ⁿ M`. -/
@[simp]
theorem exteriorPowerFiltration_zero (n : ℕ) : N.exteriorPowerFiltration n 0 = ⊤ := by
  rw [eq_top_iff, ← exteriorPower.ιMulti_span, span_le]
  rintro - ⟨v, rfl⟩
  exact ιMulti_mem_exteriorPowerFiltration (s := ∅) le_rfl (by simp)

/-- The extension filtration is decreasing: `Fʲ ⋀ⁿ M ≤ Fⁱ ⋀ⁿ M` for `i ≤ j`. -/
theorem exteriorPowerFiltration_antitone (n : ℕ) : Antitone (N.exteriorPowerFiltration n) :=
  fun _ _ hij ↦ exteriorPowerFiltration_le_iff.mpr fun _ _ hs hv ↦
    ιMulti_mem_exteriorPowerFiltration (hij.trans hs) hv

/-- A wedge of `n` vectors has at most `n` factors in `N`, so `Fⁱ ⋀ⁿ M = 0` for `i > n`. -/
theorem exteriorPowerFiltration_eq_bot_of_lt {n i : ℕ} (h : n < i) :
    N.exteriorPowerFiltration n i = ⊥ := by
  refine eq_bot_iff.mpr (exteriorPowerFiltration_le_iff.mpr fun v s hs _ ↦ ?_)
  have := s.card_le_univ
  simp only [Fintype.card_fin] at this
  omega

/-- The extension filtration is monotone in the submodule. -/
theorem exteriorPowerFiltration_mono {N N' : Submodule R M} (h : N ≤ N') (n i : ℕ) :
    N.exteriorPowerFiltration n i ≤ N'.exteriorPowerFiltration n i :=
  exteriorPowerFiltration_le_iff.mpr fun _ _ hs hv ↦
    ιMulti_mem_exteriorPowerFiltration hs fun k hk ↦ h (hv k hk)

/-- For `N = ⊤` every wedge of `n` vectors has `n` factors in `N`, so `Fⁱ ⋀ⁿ M = ⋀ⁿ M` for
`i ≤ n`. -/
theorem exteriorPowerFiltration_top {n i : ℕ} (h : i ≤ n) :
    (⊤ : Submodule R M).exteriorPowerFiltration n i = ⊤ := by
  rw [eq_top_iff, ← exteriorPower.ιMulti_span, span_le]
  rintro - ⟨v, rfl⟩
  exact ιMulti_mem_exteriorPowerFiltration (s := Finset.univ) (by simpa using h) (by simp)

/-- For `N = 0` a wedge with a factor in `N` vanishes, so `Fⁱ ⋀ⁿ M = 0` for `i > 0`. -/
theorem exteriorPowerFiltration_bot {n i : ℕ} (h : 0 < i) :
    (⊥ : Submodule R M).exteriorPowerFiltration n i = ⊥ := by
  refine eq_bot_iff.mpr (exteriorPowerFiltration_le_iff.mpr fun v s hs hv ↦ ?_)
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (h.trans_le hs)
  rw [mem_bot]
  exact AlternatingMap.map_coord_zero _ k ((mem_bot R).mp (hv k hk))

/-- Naturality of the extension filtration: a linear map `g : M → M₂` carrying `N` into `N₂`
carries `Fⁱ ⋀ⁿ M` into `Fⁱ ⋀ⁿ M₂`. -/
theorem map_exteriorPowerFiltration_le {M₂ : Type*} [AddCommGroup M₂] [Module R M₂]
    {N₂ : Submodule R M₂} (g : M →ₗ[R] M₂) (hg : ∀ x ∈ N, g x ∈ N₂) (n i : ℕ) :
    (N.exteriorPowerFiltration n i).map (exteriorPower.map n g) ≤
      N₂.exteriorPowerFiltration n i := by
  rw [map_le_iff_le_comap, exteriorPowerFiltration_le_iff]
  intro v s hs hv
  rw [mem_comap, exteriorPower.map_apply_ιMulti]
  exact ιMulti_mem_exteriorPowerFiltration hs fun k hk ↦ hg _ (hv k hk)

variable {N} in
/-- The extension filtration is multiplicative: the wedge product of `x ∈ Fᵏ ⋀ⁱ M` and
`y ∈ Fˡ ⋀ʲ M` lies in `Fᵏ⁺ˡ ⋀ⁱ⁺ʲ M`. -/
theorem wedge_mem_exteriorPowerFiltration {i j k l : ℕ} {x : ⋀[R]^i M} {y : ⋀[R]^j M}
    (hx : x ∈ N.exteriorPowerFiltration i k) (hy : y ∈ N.exteriorPowerFiltration j l) :
    exteriorPower.wedge R M i j x y ∈ N.exteriorPowerFiltration (i + j) (k + l) := by
  rw [exteriorPowerFiltration] at hx hy
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨u, ⟨s, hs, hu⟩, rfl⟩ := hx
    obtain ⟨w, ⟨t, ht, hw⟩, rfl⟩ := hy
    rw [exteriorPower.wedge_ιMulti]
    -- The factors of `Fin.append u w` indexed by `s` and by the shift of `t` lie in `N`.
    have hdisj : Disjoint (s.map (Fin.castAddEmb j)) (t.map (Fin.natAddEmb i)) := by
      simp only [Finset.disjoint_left, Finset.mem_map]
      rintro _ ⟨m, -, rfl⟩ ⟨m', -, hm'⟩
      exact absurd (congrArg Fin.val hm') (by simp; omega)
    refine ιMulti_mem_exteriorPowerFiltration
      (s := (s.map (Fin.castAddEmb j)).disjUnion (t.map (Fin.natAddEmb i)) hdisj) ?_ fun m hm ↦ ?_
    · rw [Finset.card_disjUnion, Finset.card_map, Finset.card_map]
      omega
    simp only [Finset.mem_disjUnion, Finset.mem_map] at hm
    rcases hm with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
    · simpa using hu m hm
    · simpa using hw m hm
  | zero_left => simp
  | zero_right => rw [map_zero]; exact zero_mem _
  | add_left _ _ _ _ _ _ h h' => rw [map_add, LinearMap.add_apply]; exact add_mem h h'
  | add_right _ _ _ _ _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul_left r _ _ _ _ h => rw [map_smul, LinearMap.smul_apply]; exact smul_mem _ r h
  | smul_right r _ _ _ _ h => rw [map_smul]; exact smul_mem _ r h

variable {N} in
/-- Multiplicativity of the extension filtration, read in the exterior algebra: an element of
`⋀ⁿ M` that is the product of `x ∈ Fᵏ ⋀ⁱ M` and `y ∈ Fˡ ⋀ʲ M` lies in `Fᵏ⁺ˡ ⋀ⁿ M`. Unlike
`wedge_mem_exteriorPowerFiltration`, the degree `n` need not be syntactically `i + j`. -/
theorem mem_exteriorPowerFiltration_of_coe_eq_mul {i j k l n : ℕ}
    {x : ⋀[R]^i M} {y : ⋀[R]^j M} {z : ⋀[R]^n M} (hx : x ∈ N.exteriorPowerFiltration i k)
    (hy : y ∈ N.exteriorPowerFiltration j l) (hz : (z : ExteriorAlgebra R M) = x * y) :
    z ∈ N.exteriorPowerFiltration n (k + l) := by
  by_cases h : i + j = n
  · subst h
    obtain rfl : z = exteriorPower.wedge R M i j x y :=
      Subtype.ext (by rw [hz, exteriorPower.coe_wedge])
    exact wedge_mem_exteriorPowerFiltration hx hy
  -- Otherwise `z` is homogeneous of the two degrees `n` and `i + j`, so it vanishes.
  have hmem : (z : ExteriorAlgebra R M) ∈ ⋀[R]^(i + j) M :=
    hz ▸ SetLike.mul_mem_graded x.property y.property
  have hz0 : z = 0 := by
    by_contra hne
    exact h (DirectSum.degree_eq_of_mem_mem (fun m ↦ ⋀[R]^m M) hmem z.property (by simpa using hne))
  rw [hz0]
  exact zero_mem _

/-! ### The extension filtration as the image of the wedge product -/

section range

open ExteriorAlgebra

/-- A family of submodules of the exterior algebra that contains `1` in index `0`, is stable under
left multiplication by every vector, and is moved up one index by left multiplication by a vector
of `N`, contains in index `i` every wedge with at least `i` factors in `N`. -/
private theorem ιMulti_mem_of_forall_ι_mul_mem (S : ℕ → Submodule R (ExteriorAlgebra R M))
    (h0 : 1 ∈ S 0) (hall : ∀ (z : M) (i : ℕ), ∀ x ∈ S i, ι R z * x ∈ S i)
    (hN : ∀ z ∈ N, ∀ (i : ℕ), ∀ x ∈ S i, ι R z * x ∈ S (i + 1)) :
    ∀ {n : ℕ} (v : Fin n → M) (s : Finset (Fin n)), (∀ k ∈ s, v k ∈ N) →
      ιMulti R n v ∈ S s.card := by
  intro n
  induction n with
  | zero =>
    intro v s _
    rw [Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty s), ιMulti_zero_apply]
    exact h0
  | succ n ih =>
    intro v s hv
    classical
    rw [ιMulti_succ_apply]
    set t : Finset (Fin n) := s.preimage Fin.succ (Fin.succ_injective _).injOn
    have ht : ∀ k ∈ t, Matrix.vecTail v k ∈ N := fun k hk ↦ hv _ (Finset.mem_preimage.mp hk)
    have ht' : t = ({k | k.succ ∈ s} : Finset (Fin n)) := by
      ext k
      rw [Finset.mem_preimage, Finset.mem_filter, and_iff_right (Finset.mem_univ k)]
    have hcard : s.card = (if (0 : Fin (n + 1)) ∈ s then 1 else 0) + t.card := by
      rw [ht', ← Fin.card_filter_univ_succ' (· ∈ s), Finset.filter_mem_eq_inter,
        Finset.univ_inter]
    by_cases h0s : (0 : Fin (n + 1)) ∈ s
    · rw [show s.card = t.card + 1 by simp only [h0s, ite_true] at hcard; omega]
      exact hN _ (hv 0 h0s) _ _ (ih _ t ht)
    · rw [show s.card = t.card by simp only [h0s, ite_false] at hcard; omega]
      exact hall _ _ _ (ih _ t ht)

variable (f : M' →ₗ[R] M)

/-- The submodule `f(⋀ⁱ M') · ⋀ M` of the exterior algebra of `M`. -/
private abbrev mulTop (i : ℕ) : Submodule R (ExteriorAlgebra R M) :=
  (⋀[R]^i M').map (ExteriorAlgebra.map f).toLinearMap * ⊤

private theorem one_mem_mulTop : (1 : ExteriorAlgebra R M) ∈ mulTop f 0 := by
  rw [← mul_one (1 : ExteriorAlgebra R M)]
  exact mul_mem_mul ⟨1, SetLike.GradedOne.one_mem, by simp⟩ mem_top

/-- `f(⋀ⁱ M') · ⋀ M` lies in a submodule `P` exactly when every product `f a * b` with
`a ∈ ⋀ⁱ M'` does. -/
private theorem mulTop_le_iff {i : ℕ} {P : Submodule R (ExteriorAlgebra R M)} :
    mulTop f i ≤ P ↔ ∀ a ∈ ⋀[R]^i M', ∀ b, ExteriorAlgebra.map f a * b ∈ P := by
  simp only [mulTop, Submodule.mul_le, mem_map, mem_top, forall_const, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, AlgHom.toLinearMap_apply]

private theorem ι_mul_mem_mulTop (z : M) (i : ℕ) (x : ExteriorAlgebra R M)
    (hx : x ∈ mulTop f i) : ι R z * x ∈ mulTop f i := by
  refine (mulTop_le_iff f (P := (mulTop f i).comap (LinearMap.mulLeft R (ι R z)))).mpr
    (fun a ha b ↦ ?_) hx
  rw [mem_comap, LinearMap.mulLeft_apply, ← mul_assoc,
    TauCeti.ExteriorAlgebra.mul_eq_neg_one_pow_smul_mul_of_mem
    (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one z)
    (f.exteriorAlgebra_map_mem_exteriorPower ha), smul_mul_assoc, mul_assoc]
  exact smul_mem _ _ (mul_mem_mul ⟨a, ha, rfl⟩ mem_top)

private theorem ι_mul_mem_mulTop_succ (y : M') (i : ℕ) (x : ExteriorAlgebra R M)
    (hx : x ∈ mulTop f i) : ι R (f y) * x ∈ mulTop f (i + 1) := by
  refine (mulTop_le_iff f (P := (mulTop f (i + 1)).comap (LinearMap.mulLeft R (ι R (f y))))).mpr
    (fun a ha b ↦ ?_) hx
  rw [mem_comap, LinearMap.mulLeft_apply, ← mul_assoc, ← ExteriorAlgebra.map_apply_ι, ← map_mul]
  exact mul_mem_mul ⟨_, TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower y ha, rfl⟩ mem_top

/-- Every wedge of `n` vectors whose factors indexed by `s` lie in the range of `f` belongs to
`f(⋀ᵏ M') · ⋀ M` for `k = s.card`. -/
private theorem ιMulti_mem_mulTop {n : ℕ} (v : Fin n → M) (s : Finset (Fin n))
    (hv : ∀ k ∈ s, v k ∈ LinearMap.range f) : ιMulti R n v ∈ mulTop f s.card :=
  ιMulti_mem_of_forall_ι_mul_mem (N := LinearMap.range f) (mulTop f) (one_mem_mulTop f)
    (ι_mul_mem_mulTop f) (fun _ hz i x hx ↦ by
      obtain ⟨y, rfl⟩ := hz
      exact ι_mul_mem_mulTop_succ f y i x hx) v s hv

/-- Every wedge of `n` vectors at least `i` of which lie in the range of `f` belongs to
`f(⋀ⁱ M') · ⋀ M`. -/
private theorem ιMulti_mem_mulTop_of_le {n i : ℕ} {v : Fin n → M} {s : Finset (Fin n)}
    (hs : i ≤ s.card) (hv : ∀ k ∈ s, v k ∈ LinearMap.range f) : ιMulti R n v ∈ mulTop f i := by
  obtain ⟨t, hts, rfl⟩ := Finset.exists_subset_card_eq hs
  exact ιMulti_mem_mulTop f v t fun k hk ↦ hv k (hts hk)

/-- The degree-`(i + j)` part of an element of `f(⋀ⁱ M') · ⋀ M` is a wedge product `f a ∧ b` with
`a ∈ ⋀ⁱ M'` and `b ∈ ⋀ʲ M`. -/
private theorem proj_mem_range_of_mem_mulTop (i j : ℕ) (x : ExteriorAlgebra R M)
    (hx : x ∈ mulTop f i) :
    TauCeti.homogeneousProj (fun k ↦ ⋀[R]^k M) (i + j) x ∈
      LinearMap.range (f.exteriorPowerWedge i j) := by
  refine (mulTop_le_iff f (P := (LinearMap.range (f.exteriorPowerWedge i j)).comap
    (TauCeti.homogeneousProj (fun k ↦ ⋀[R]^k M) (i + j)))).mpr (fun a ha b ↦ ?_) hx
  refine ⟨⟨a, ha⟩ ⊗ₜ TauCeti.homogeneousProj (fun k ↦ ⋀[R]^k M) j b, Subtype.ext ?_⟩
  rw [LinearMap.coe_exteriorPowerWedge_tmul, TauCeti.homogeneousProj_apply,
    TauCeti.homogeneousProj_apply,
    DirectSum.coe_decompose_mul_of_left_mem_of_le (fun i ↦ ⋀[R]^i M)
      (f.exteriorAlgebra_map_mem_exteriorPower ha) (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

/-- Every factor of a wedge in the image of `⋀ⁱ f` lies in `range f`: `⋀ⁱ f` maps `⋀ⁱ M'` into
`Fⁱ ⋀ⁱ M` for `N = range f`. -/
theorem _root_.LinearMap.map_mem_exteriorPowerFiltration_range {i : ℕ} (a : ⋀[R]^i M') :
    exteriorPower.map i f a ∈ (LinearMap.range f).exteriorPowerFiltration i i :=
  map_exteriorPowerFiltration_le ⊤ f (fun x _ ↦ LinearMap.mem_range_self f x) i i
    (mem_map_of_mem (by simp [exteriorPowerFiltration_top le_rfl]))

/-- The extension filtration of `N = range f` is multiplicative: the wedge product `f a ∧ b` of
`a ∈ ⋀ⁱ M'` and `b ∈ Fᵏ ⋀ʲ M` lies in `Fⁱ⁺ᵏ ⋀ⁱ⁺ʲ M`. -/
theorem _root_.LinearMap.exteriorPowerWedge_tmul_mem_exteriorPowerFiltration {i j k : ℕ}
    (a : ⋀[R]^i M') {b : ⋀[R]^j M} (hb : b ∈ (LinearMap.range f).exteriorPowerFiltration j k) :
    f.exteriorPowerWedge i j (a ⊗ₜ b) ∈
      (LinearMap.range f).exteriorPowerFiltration (i + j) (i + k) := by
  simpa [LinearMap.exteriorPowerWedge] using
    wedge_mem_exteriorPowerFiltration (f.map_mem_exteriorPowerFiltration_range a) hb

/-- The extension filtration of the range of `f : M' → M` is the image of the wedge product:
`Fⁱ ⋀ⁱ⁺ʲ M` is the image of `⋀ⁱ M' ⊗ ⋀ʲ M → ⋀ⁱ⁺ʲ M`, `a ⊗ b ↦ f a ∧ b`. -/
theorem exteriorPowerFiltration_range_eq_range (i j : ℕ) :
    (LinearMap.range f).exteriorPowerFiltration (i + j) i =
      LinearMap.range (f.exteriorPowerWedge i j) := by
  apply le_antisymm
  · rw [exteriorPowerFiltration_le_iff]
    intro v s hs hv
    have := proj_mem_range_of_mem_mulTop f i j _ (ιMulti_mem_mulTop_of_le f hs hv)
    rwa [← exteriorPower.ιMulti_apply_coe,
      TauCeti.homogeneousProj_apply_of_mem (fun k ↦ ⋀[R]^k M)
        (exteriorPower.ιMulti R (i + j) v).property] at this
  · rw [LinearMap.range_eq_map, ← TensorProduct.span_tmul_eq_top, map_span_le]
    rintro - ⟨a, b, rfl⟩
    simpa using f.exteriorPowerWedge_tmul_mem_exteriorPowerFiltration (k := 0) a (by simp)

end range

end Submodule

/-! ### The split case -/

namespace TauCeti

namespace exteriorPower

open Submodule

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A wedge product `a ∧ b` of `a ∈ ⋀ᵖ M` and `b ∈ ⋀^q N` lies in the `p`th step of the extension
filtration of the first factor of `M × N`. -/
theorem wedgeTensor_mem_exteriorPowerFiltration (p q n : ℕ) (h : p + q = n)
    (t : ⋀[R]^p M ⊗[R] ⋀[R]^q N) :
    wedgeTensor R M N p q n h t ∈
      (LinearMap.range (LinearMap.inl R M N)).exteriorPowerFiltration n p := by
  subst h
  rw [exteriorPowerFiltration_range_eq_range]
  have hcomp : (LinearMap.inl R M N).exteriorPowerWedge p q ∘ₗ
        TensorProduct.map LinearMap.id (_root_.exteriorPower.map q (LinearMap.inr R M N)) =
      wedgeTensor R M N p q (p + q) rfl :=
    TensorProduct.ext' fun a b ↦ Subtype.ext (by simp)
  exact ⟨_, LinearMap.congr_fun hcomp t⟩

/-- In the exterior algebra of `M × N`, the bidegree-`(k, m)` component of `a ∧ y`, for
`a ∈ ⋀ᵖ M` and any `y`, vanishes when `k < p`. -/
private theorem map_proj_prodEquivTensor_map_inl_mul {p k : ℕ} (hk : k < p) (m : ℕ)
    {a : ExteriorAlgebra R M} (ha : a ∈ ⋀[R]^p M) (y : ExteriorAlgebra R (M × N)) :
    TensorProduct.map (homogeneousProj (fun i ↦ ⋀[R]^i M) k)
        (homogeneousProj (fun i ↦ ⋀[R]^i N) m) ((GradedTensorProduct.of R _ _).symm
      (ExteriorAlgebra.prodEquivTensor R M N
        (ExteriorAlgebra.map (LinearMap.inl R M N) a * y))) = 0 := by
  have hinl :
      ExteriorAlgebra.prodEquivTensor R M N (ExteriorAlgebra.map (LinearMap.inl R M N) a) =
        a ᵍ⊗ₜ[R] (1 : ExteriorAlgebra R N) := by
    rw [← AlgEquiv.apply_symm_apply (ExteriorAlgebra.prodEquivTensor R M N) (a ᵍ⊗ₜ[R] 1),
      ExteriorAlgebra.prodEquivTensor_symm_tmul, map_one, mul_one]
  rw [map_mul, hinl]
  generalize ExteriorAlgebra.prodEquivTensor R M N y = Y
  obtain ⟨Y, rfl⟩ := (GradedTensorProduct.of R (fun i ↦ ⋀[R]^i M) (fun i ↦ ⋀[R]^i N)).surjective Y
  induction Y using TensorProduct.inductionOn with
  | add Y Y' hY hY' => rw [map_add, mul_add, map_add, map_add, hY, hY', add_zero]
  | tmul c d =>
    induction c using DirectSum.Decomposition.inductionOn (fun i ↦ ⋀[R]^i M) with
    | zero => simp
    | add c c' hc hc' => rw [TensorProduct.add_tmul, map_add, mul_add, map_add, map_add, hc, hc',
        add_zero]
    | @homogeneous q c =>
      have hac : a * c ∈ ⋀[R]^(p + q) M := SetLike.mul_mem_graded ha c.property
      have hproj : homogeneousProj (fun i ↦ ⋀[R]^i M) k (a * c) = 0 :=
        homogeneousProj_apply_of_mem_ne (fun i ↦ ⋀[R]^i M) hac (by omega)
      rw [← GradedTensorProduct.tmul, GradedTensorProduct.tmul_one_mul_coe_tmul,
        GradedTensorProduct.tmul, GradedTensorProduct.of_symm_of, TensorProduct.map_tmul, hproj,
        TensorProduct.zero_tmul]

/-- **The ordered split comparison.** For the first factor of `M × N`, an element `x` of
`⋀ⁿ (M × N)` lies in the extension filtration `Fⁱ` exactly when the components of
`prodEquivTensor x ∈ ⨁ₖ ⋀ᵏ M ⊗ ⋀ⁿ⁻ᵏ N` of index `k < i` vanish. Thus `Fⁱ` corresponds to the
summands `⋀ᵏ M ⊗ ⋀ⁿ⁻ᵏ N` with `k ≥ i`. -/
theorem mem_exteriorPowerFiltration_range_inl_iff {n i : ℕ} {x : ⋀[R]^n (M × N)} :
    x ∈ (LinearMap.range (LinearMap.inl R M N)).exteriorPowerFiltration n i ↔
      ∀ k : Fin (n + 1), (k : ℕ) < i → prodEquivTensor R M N n x k = 0 := by
  constructor
  · intro hx k hk
    suffices (LinearMap.range (LinearMap.inl R M N)).exteriorPowerFiltration n i ≤
        LinearMap.ker (DirectSum.component R _ _ k ∘ₗ (prodEquivTensor R M N n).toLinearMap) from
      this hx
    rw [exteriorPowerFiltration_le_iff]
    intro v s hs hv
    have hmem := Submodule.ιMulti_mem_mulTop_of_le (LinearMap.inl R M N) hs hv
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      ← DirectSum.apply_eq_component, prodEquivTensor_apply, _root_.exteriorPower.ιMulti_apply_coe]
    have key : Submodule.mulTop (LinearMap.inl R M N) i ≤ LinearMap.ker
        (TensorProduct.map (homogeneousProj (fun i ↦ ⋀[R]^i M) k)
            (homogeneousProj (fun i ↦ ⋀[R]^i N) (n - k)) ∘ₗ
          (GradedTensorProduct.of R (fun i ↦ ⋀[R]^i M) (fun i ↦ ⋀[R]^i N)).symm.toLinearMap ∘ₗ
          (ExteriorAlgebra.prodEquivTensor R M N).toLinearMap) :=
      (Submodule.mulTop_le_iff _).mpr fun a ha b ↦ map_proj_prodEquivTensor_map_inl_mul hk _ ha b
    simpa only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      AlgEquiv.toLinearMap_apply] using key hmem
  · intro hx
    rw [← (prodEquivTensor R M N n).symm_apply_apply x,
      ← DirectSum.sum_univ_of (prodEquivTensor R M N n x), map_sum]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    by_cases hk : (k : ℕ) < i
    · rw [hx k hk, map_zero, map_zero]
      exact zero_mem _
    · rw [← DirectSum.lof_eq_of R, prodEquivTensor_symm_lof]
      exact exteriorPowerFiltration_antitone _ _ (not_lt.mp hk)
        (wedgeTensor_mem_exteriorPowerFiltration _ _ _ _ _)

/-- The inverse of the exterior sum comparison carries the summand `⋀ⁱ M ⊗ ⋀ⁿ⁻ⁱ N` into the `i`th
step of the extension filtration of the first factor. -/
theorem prodEquivTensor_symm_lof_mem_exteriorPowerFiltration (n : ℕ) (i : Fin (n + 1))
    (t : ⋀[R]^(i : ℕ) M ⊗[R] ⋀[R]^(n - i) N) :
    (prodEquivTensor R M N n).symm (DirectSum.lof R _ _ i t) ∈
      (LinearMap.range (LinearMap.inl R M N)).exteriorPowerFiltration n i := by
  rw [prodEquivTensor_symm_lof]
  exact wedgeTensor_mem_exteriorPowerFiltration _ _ _ _ _

/-- The `i`th component of the exterior sum comparison, restricted to the `i`th step `Fⁱ` of the
extension filtration of the first factor of `M × N`. It is surjective
(`prodFiltrationComponent_surjective`) with kernel `Fⁱ⁺¹` (`ker_prodFiltrationComponent`). -/
def prodFiltrationComponent (n : ℕ) (i : Fin (n + 1)) :
    (LinearMap.range (LinearMap.inl R M N)).exteriorPowerFiltration n i →ₗ[R]
      ⋀[R]^(i : ℕ) M ⊗[R] ⋀[R]^(n - i) N :=
  DirectSum.component R _ _ i ∘ₗ (prodEquivTensor R M N n).toLinearMap ∘ₗ Submodule.subtype _

/-- `prodFiltrationComponent` is the `i`th component of the exterior sum comparison. -/
@[simp]
theorem prodFiltrationComponent_apply (n : ℕ) (i : Fin (n + 1))
    (x : (LinearMap.range (LinearMap.inl R M N)).exteriorPowerFiltration n i) :
    prodFiltrationComponent n i x = prodEquivTensor R M N n x i :=
  (rfl)

/-- `prodFiltrationComponent` sends the wedge product of `t ∈ ⋀ⁱ M ⊗ ⋀ⁿ⁻ⁱ N` back to `t`. -/
theorem prodFiltrationComponent_prodEquivTensor_symm_lof (n : ℕ) (i : Fin (n + 1))
    (t : ⋀[R]^(i : ℕ) M ⊗[R] ⋀[R]^(n - i) N) :
    prodFiltrationComponent n i
      ⟨_, prodEquivTensor_symm_lof_mem_exteriorPowerFiltration n i t⟩ = t := by
  rw [prodFiltrationComponent_apply, LinearEquiv.apply_symm_apply, DirectSum.lof_eq_of,
    DirectSum.of_eq_same]

/-- `prodFiltrationComponent` maps `Fⁱ` onto `⋀ⁱ M ⊗ ⋀ⁿ⁻ⁱ N`. -/
theorem prodFiltrationComponent_surjective (n : ℕ) (i : Fin (n + 1)) :
    Function.Surjective (prodFiltrationComponent (R := R) (M := M) (N := N) n i) := fun t ↦
  ⟨_, prodFiltrationComponent_prodEquivTensor_symm_lof n i t⟩

/-- The kernel of `prodFiltrationComponent` on `Fⁱ` is `Fⁱ⁺¹`. -/
theorem ker_prodFiltrationComponent (n : ℕ) (i : Fin (n + 1)) :
    LinearMap.ker (prodFiltrationComponent (R := R) (M := M) (N := N) n i) =
      ((LinearMap.range (LinearMap.inl R M N)).exteriorPowerFiltration n ((i : ℕ) + 1)).comap
        ((LinearMap.range (LinearMap.inl R M N)).exteriorPowerFiltration n i).subtype := by
  ext x
  have hx := mem_exteriorPowerFiltration_range_inl_iff.mp x.property
  rw [LinearMap.mem_ker, prodFiltrationComponent_apply, Submodule.mem_comap,
    Submodule.subtype_apply, mem_exteriorPowerFiltration_range_inl_iff]
  refine ⟨fun h k hk ↦ ?_, fun h ↦ h i (Nat.lt_succ_self _)⟩
  rcases (Nat.lt_succ_iff.mp hk).lt_or_eq with hk | hk
  · exact hx k hk
  · rwa [Fin.ext hk]

/-- The wedge product `⋀ᵖ M ⊗ ⋀^q N → ⋀ⁿ (M × N)` meets the step `Fᵖ⁺¹` of the extension filtration
of the first factor only in zero. -/
theorem wedgeTensor_mem_exteriorPowerFiltration_succ_iff {p q n : ℕ} (h : p + q = n)
    {t : ⋀[R]^p M ⊗[R] ⋀[R]^q N} :
    wedgeTensor R M N p q n h t ∈
        (LinearMap.range (LinearMap.inl R M N)).exteriorPowerFiltration n (p + 1) ↔ t = 0 := by
  obtain rfl : q = n - p := by omega
  refine ⟨fun ht ↦ ?_, fun ht ↦ by simp [ht]⟩
  -- The `p`th component of the exterior sum comparison recovers `t`, and vanishes on `Fᵖ⁺¹`.
  have hp : p < n + 1 := by omega
  have e : wedgeTensor R M N p (n - p) n h t =
      (prodEquivTensor R M N n).symm (DirectSum.lof R _ _ ⟨p, hp⟩ t) :=
    (prodEquivTensor_symm_lof n ⟨p, hp⟩ t).symm
  rw [e, mem_exteriorPowerFiltration_range_inl_iff] at ht
  simpa using ht ⟨p, hp⟩ (Nat.lt_succ_self p)

/-! ### The kernel of an exterior power of a surjection -/

variable {M'' : Type*} [AddCommGroup M''] [Module R M'']

/-- **The kernel of an exterior power of a surjection.** For a surjective linear map `g`, the
kernel of `⋀ⁿ g` is the first step `F¹ ⋀ⁿ M` of the extension filtration of `ker g`: it is spanned
by the wedges with a factor in `ker g`. -/
theorem ker_map_of_surjective {g : M →ₗ[R] M''} (hg : Function.Surjective g) (n : ℕ) :
    LinearMap.ker (_root_.exteriorPower.map n g) =
      (LinearMap.ker g).exteriorPowerFiltration n 1 := by
  set F := (LinearMap.ker g).exteriorPowerFiltration n 1
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · -- The quotient map `⋀ⁿ M → ⋀ⁿ M ⧸ F` kills every wedge with a factor in `ker g`, so it factors
    -- through `M ⧸ ker g ≃ M''`, giving a left inverse `⋀ⁿ M'' → ⋀ⁿ M ⧸ F` of `⋀ⁿ g` modulo `F`.
    have hα : F.mkQ.compAlternatingMap (_root_.exteriorPower.ιMulti R n) ∈
        (LinearMap.ker g).conormalForms (Fin n) (⋀[R]^n M ⧸ F) := by
      classical
      refine mem_conormalForms.mpr fun v k hk ↦ ?_
      simpa [Quotient.mk_eq_zero] using
        ιMulti_mem_exteriorPowerFiltration (s := {k}) (by simp) (by simpa using hk)
    obtain ⟨β, hβ⟩ := exists_compLinearMap_mkQ_eq hα
    have key : _root_.exteriorPower.alternatingMapLinearEquiv
        (β.compLinearMap (g.quotKerEquivOfSurjective hg).symm.toLinearMap) ∘ₗ
          _root_.exteriorPower.map n g = F.mkQ := by
      refine _root_.exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
      simp [← hβ, Function.comp_def]
    simpa [LinearMap.mem_ker.mp hx] using (LinearMap.congr_fun key x).symm
  · rw [exteriorPowerFiltration_le_iff]
    intro v s hs hv
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hs)
    rw [LinearMap.mem_ker, _root_.exteriorPower.map_apply_ιMulti]
    exact AlternatingMap.map_coord_zero _ k (LinearMap.mem_ker.mp (hv k hk))

end exteriorPower

end TauCeti

/-! ### The graded pieces for an exact sequence -/

namespace Function.Exact

open Submodule

variable {R M M' M'' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] [AddCommGroup M''] [Module R M''] {f : M' →ₗ[R] M} {g : M →ₗ[R] M''}

/-- Two lifts to `⋀ʲ M` of the same element of `⋀ʲ M''` have the same wedge product with `f a`
modulo `Fⁱ⁺¹`. -/
private theorem mk_exteriorPowerWedge_tmul_eq (hfg : Function.Exact f g)
    (hg : Function.Surjective g) {i j : ℕ} (a : ⋀[R]^i M') {b b' : ⋀[R]^j M}
    (h : exteriorPower.map j g b = exteriorPower.map j g b') :
    (Submodule.Quotient.mk (f.exteriorPowerWedge i j (a ⊗ₜ b)) :
        ⋀[R]^(i + j) M ⧸ (LinearMap.range f).exteriorPowerFiltration (i + j) (i + 1)) =
      Submodule.Quotient.mk (f.exteriorPowerWedge i j (a ⊗ₜ b')) := by
  rw [Submodule.Quotient.eq, ← map_sub, ← TensorProduct.tmul_sub]
  refine f.exteriorPowerWedge_tmul_mem_exteriorPowerFiltration a ?_
  rw [← hfg.linearMap_ker_eq, ← TauCeti.exteriorPower.ker_map_of_surjective hg]
  simp [h]

/-- The canonical map `⋀ⁱ M' ⊗ ⋀ʲ M'' → ⋀ⁱ⁺ʲ M ⧸ Fⁱ⁺¹` of the exterior-power extension filtration
`Fᵏ` of the image of `M'`, for an exact sequence `M' → M → M'' → 0`. It sends `a ⊗ g b` to the class
of `f a ∧ b` (`exteriorPowerGradedMap_tmul_map`) and its range is the image of `Fⁱ`
(`range_exteriorPowerGradedMap`). When `f` is injective and `M''` is projective the map is
injective, so it identifies `⋀ⁱ M' ⊗ ⋀ʲ M''` with the graded piece `Fⁱ / Fⁱ⁺¹`
(`exteriorPowerGradedEquiv`). -/
def exteriorPowerGradedMap (hfg : Function.Exact f g) (hg : Function.Surjective g) (i j : ℕ) :
    ⋀[R]^i M' ⊗[R] ⋀[R]^j M'' →ₗ[R]
      ⋀[R]^(i + j) M ⧸ (LinearMap.range f).exteriorPowerFiltration (i + j) (i + 1) :=
  -- Lift along a set-theoretic section `σ` of `⋀ʲ g`; the result does not depend on the lift.
  let σ := Function.surjInv (exteriorPower.map_surjective (n := j) hg)
  have hσ (c : ⋀[R]^j M'') : exteriorPower.map j g (σ c) = c := Function.surjInv_eq _ c
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun a c ↦ Submodule.Quotient.mk (f.exteriorPowerWedge i j (a ⊗ₜ σ c)))
    (fun a a' c ↦ by simp [TensorProduct.add_tmul])
    (fun r a c ↦ by simp [← TensorProduct.smul_tmul'])
    (fun a c c' ↦ by
      rw [← Submodule.Quotient.mk_add, ← map_add, ← TensorProduct.tmul_add]
      exact mk_exteriorPowerWedge_tmul_eq hfg hg a (by simp [hσ]))
    (fun r a c ↦ by
      rw [← Submodule.Quotient.mk_smul, ← map_smul, ← TensorProduct.tmul_smul]
      exact mk_exteriorPowerWedge_tmul_eq hfg hg a (by simp [hσ]))

/-- The canonical map of the graded pieces sends `a ⊗ g b` to the class of `f a ∧ b`. -/
@[simp]
theorem exteriorPowerGradedMap_tmul_map (hfg : Function.Exact f g) (hg : Function.Surjective g)
    {i j : ℕ} (a : ⋀[R]^i M') (b : ⋀[R]^j M) :
    hfg.exteriorPowerGradedMap hg i j (a ⊗ₜ exteriorPower.map j g b) =
      Submodule.Quotient.mk (f.exteriorPowerWedge i j (a ⊗ₜ b)) := by
  simp only [exteriorPowerGradedMap, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
  exact mk_exteriorPowerWedge_tmul_eq hfg hg a (Function.surjInv_eq _ _)

/-- The canonical map of the graded pieces, composed with `⋀ⁱ M' ⊗ ⋀ʲ g`, is the wedge product
followed by the quotient map. This characterizes it, since `⋀ⁱ M' ⊗ ⋀ʲ g` is surjective. -/
theorem exteriorPowerGradedMap_comp_lTensor (hfg : Function.Exact f g)
    (hg : Function.Surjective g) (i j : ℕ) :
    hfg.exteriorPowerGradedMap hg i j ∘ₗ (exteriorPower.map j g).lTensor (⋀[R]^i M') =
      mkQ _ ∘ₗ f.exteriorPowerWedge i j :=
  TensorProduct.ext' fun a b ↦ by simp

/-- The range of the canonical map of the graded pieces is the image of `Fⁱ ⋀ⁱ⁺ʲ M` in
`⋀ⁱ⁺ʲ M ⧸ Fⁱ⁺¹`. -/
theorem range_exteriorPowerGradedMap (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (i j : ℕ) :
    LinearMap.range (hfg.exteriorPowerGradedMap hg i j) =
      ((LinearMap.range f).exteriorPowerFiltration (i + j) i).map (mkQ _) := by
  rw [← LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
      (LinearMap.lTensor_surjective _ (exteriorPower.map_surjective hg))),
    exteriorPowerGradedMap_comp_lTensor, LinearMap.range_comp,
    exteriorPowerFiltration_range_eq_range]

/-- Let `M' → M → M'' → 0` be an exact sequence with first map `f`, such that `⋀ʳ⁺¹ M'' = 0`. Then
the products `f a ∧ b` with `a` in `⋀ⁿ M'` and `b` in `⋀ʳ M` span `⋀ⁿ⁺ʳ M`. -/
theorem exteriorPowerWedge_surjective (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (n : ℕ) {r : ℕ} [Subsingleton (⋀[R]^(r + 1) M'')] :
    Function.Surjective (f.exteriorPowerWedge n r) := by
  -- The first `n` steps of the extension filtration of the image of `f` are all of `⋀ⁿ⁺ʳ M`.
  have key (i : ℕ) (hi : i ≤ n) :
      (LinearMap.range f).exteriorPowerFiltration (n + r) i = ⊤ := by
    induction i with
    | zero => exact exteriorPowerFiltration_zero _ _
    | succ i ih =>
      obtain ⟨j, hj⟩ : ∃ j, n + r = i + j := ⟨n + r - i, by omega⟩
      have : Subsingleton (⋀[R]^j M'') :=
        TauCeti.exteriorPower.subsingleton_of_le (k := r + 1) (by omega)
      -- As `⋀ʲ M'' = 0`, the graded piece `Fⁱ / Fⁱ⁺¹` vanishes.
      rw [eq_top_iff, ← ih (by omega), hj, ← map_mkQ_eq_bot_iff,
        ← hfg.range_exteriorPowerGradedMap hg i j, LinearMap.range_eq_bot]
      exact Subsingleton.elim _ _
  rw [← LinearMap.range_eq_top, ← exteriorPowerFiltration_range_eq_range]
  exact key n le_rfl

/-- **The graded pieces of the exterior-power extension filtration.** For a short exact sequence
`0 → M' → M → M'' → 0` with `M''` projective, the canonical map `⋀ⁱ M' ⊗ ⋀ʲ M'' → ⋀ⁱ⁺ʲ M ⧸ Fⁱ⁺¹`
is injective. -/
theorem exteriorPowerGradedMap_injective [Module.Projective R M''] (hfg : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g) (i j : ℕ) :
    Function.Injective (hfg.exteriorPowerGradedMap hg i j) := by
  -- Split the sequence by `e : M ≃ M' × M''`, with `f = e⁻¹ ∘ inl` and `g = snd ∘ e`.
  obtain ⟨l, hl⟩ := Module.projective_lifting_property g LinearMap.id hg
  obtain ⟨e, hfe, hge⟩ := hfg.splitSurjectiveEquiv hf ⟨l, hl⟩
  set s := e.symm.toLinearMap ∘ₗ LinearMap.inr R M' M''
  have hs : g ∘ₗ s = LinearMap.id := by rw [hge]; ext; simp [s]
  have he : e.toLinearMap ∘ₗ f = LinearMap.inl R M' M'' ∘ₗ LinearMap.id := by rw [hfe]; ext <;> simp
  have hes (c : ⋀[R]^j M'') : exteriorPower.map j e.toLinearMap (exteriorPower.map j s c) =
      exteriorPower.map j (LinearMap.inr R M' M'') c := by
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp]
    congr 2
    ext <;> simp [s]
  -- Under `e`, the wedge product of `f a` with the lift `s c` of `c` is `wedgeTensor (a ⊗ c)`.
  have key : exteriorPower.map (i + j) e.toLinearMap ∘ₗ f.exteriorPowerWedge i j ∘ₗ
      (exteriorPower.map j s).lTensor _ = TauCeti.exteriorPower.wedgeTensor R M' M'' i j _ rfl := by
    rw [← LinearMap.comp_assoc, LinearMap.map_comp_exteriorPowerWedge he]
    refine TensorProduct.ext' fun a c ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, TensorProduct.map_tmul,
      exteriorPower.map_id, LinearMap.id_apply, hes]
    exact Subtype.ext (by simp)
  rw [injective_iff_map_eq_zero]
  intro t ht
  -- If `t` maps to zero, the wedge product of its lift along `⋀ⁱ M' ⊗ ⋀ʲ s` lies in `Fⁱ⁺¹`.
  have hlift : (exteriorPower.map j g).lTensor _ ((exteriorPower.map j s).lTensor (⋀[R]^i M') t) =
      t := by
    simp [← LinearMap.lTensor_comp_apply, ← exteriorPower.map_comp, hs]
  have hu : f.exteriorPowerWedge i j ((exteriorPower.map j s).lTensor _ t) ∈
      (LinearMap.range f).exteriorPowerFiltration (i + j) (i + 1) := by
    simpa [hlift, ht] using (LinearMap.congr_fun (hfg.exteriorPowerGradedMap_comp_lTensor hg i j)
      ((exteriorPower.map j s).lTensor _ t)).symm
  -- So its image `wedgeTensor t` under `e` lies in `Fⁱ⁺¹` for the first factor, and `t = 0`.
  refine (TauCeti.exteriorPower.wedgeTensor_mem_exteriorPowerFiltration_succ_iff rfl).mp ?_
  rw [← key, LinearMap.comp_apply, LinearMap.comp_apply]
  exact map_exteriorPowerFiltration_le (LinearMap.range f) e.toLinearMap
    (N₂ := LinearMap.range (LinearMap.inl R M' M''))
    (fun _ ⟨y, hy⟩ ↦ ⟨y, by simpa [hy] using (LinearMap.congr_fun he y).symm⟩) (i + j) (i + 1)
    (mem_map_of_mem hu)

/-- **The canonical graded-piece isomorphism.** For a short exact sequence `0 → M' → M → M'' → 0`
with `M''` projective, `⋀ⁱ M' ⊗ ⋀ʲ M''` is isomorphic to the graded piece `Fⁱ / Fⁱ⁺¹` of the
exterior-power extension filtration of `⋀ⁱ⁺ʲ M`, realized as the image of `Fⁱ` in
`⋀ⁱ⁺ʲ M ⧸ Fⁱ⁺¹`. It sends `a ⊗ g b` to the class of `f a ∧ b`. -/
def exteriorPowerGradedEquiv [Module.Projective R M''] (hfg : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g) (i j : ℕ) :
    ⋀[R]^i M' ⊗[R] ⋀[R]^j M'' ≃ₗ[R] ((LinearMap.range f).exteriorPowerFiltration (i + j) i).map
      ((LinearMap.range f).exteriorPowerFiltration (i + j) (i + 1)).mkQ :=
  (LinearEquiv.ofInjective _ (hfg.exteriorPowerGradedMap_injective hf hg i j)).trans
    (LinearEquiv.ofEq _ _ (hfg.range_exteriorPowerGradedMap hg i j))

/-- The canonical graded-piece isomorphism is the canonical map of the graded pieces. -/
@[simp]
theorem coe_exteriorPowerGradedEquiv_apply [Module.Projective R M''] (hfg : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g) {i j : ℕ}
    (t : ⋀[R]^i M' ⊗[R] ⋀[R]^j M'') :
    (hfg.exteriorPowerGradedEquiv hf hg i j t : ⋀[R]^(i + j) M ⧸ _) =
      hfg.exteriorPowerGradedMap hg i j t := by
  simp [exteriorPowerGradedEquiv]

/-- The component `Fⁱ ⋀ⁱ⁺ʲ M → ⋀ⁱ M' ⊗ ⋀ʲ M''` of the exterior-power extension filtration of a short
exact sequence `0 → M' → M → M'' → 0` with `M''` projective. It sends `x` to the unique `t` whose
image under the canonical map of the graded pieces is the class of `x`
(`exteriorPowerGradedComponent_eq_iff`), so it sends `f a ∧ b` to `a ⊗ g b`
(`exteriorPowerGradedComponent_exteriorPowerWedge_tmul`). It is surjective
(`exteriorPowerGradedComponent_surjective`), and its kernel is `Fⁱ⁺¹`
(`ker_exteriorPowerGradedComponent`). It is the canonical analogue, defined without choosing a
splitting, of `TauCeti.exteriorPower.prodFiltrationComponent`. -/
def exteriorPowerGradedComponent [Module.Projective R M''] (hfg : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g) (i j : ℕ) :
    (LinearMap.range f).exteriorPowerFiltration (i + j) i →ₗ[R] ⋀[R]^i M' ⊗[R] ⋀[R]^j M'' :=
  (hfg.exteriorPowerGradedEquiv hf hg i j).symm.toLinearMap ∘ₗ (mkQ _).submoduleMap _

/-- The canonical map of the graded pieces sends the component of `x ∈ Fⁱ` to the class of `x`. -/
@[simp]
theorem exteriorPowerGradedMap_exteriorPowerGradedComponent [Module.Projective R M'']
    (hfg : Function.Exact f g) (hf : Function.Injective f) (hg : Function.Surjective g) {i j : ℕ}
    (x : (LinearMap.range f).exteriorPowerFiltration (i + j) i) :
    hfg.exteriorPowerGradedMap hg i j (hfg.exteriorPowerGradedComponent hf hg i j x) =
      Submodule.Quotient.mk (x : ⋀[R]^(i + j) M) := by
  rw [← coe_exteriorPowerGradedEquiv_apply hfg hf, exteriorPowerGradedComponent]
  simp

/-- The component of `x ∈ Fⁱ` is the unique `t` whose image under the canonical map of the graded
pieces is the class of `x`. -/
theorem exteriorPowerGradedComponent_eq_iff [Module.Projective R M''] (hfg : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g) {i j : ℕ}
    {x : (LinearMap.range f).exteriorPowerFiltration (i + j) i}
    {t : ⋀[R]^i M' ⊗[R] ⋀[R]^j M''} :
    hfg.exteriorPowerGradedComponent hf hg i j x = t ↔
      hfg.exteriorPowerGradedMap hg i j t = Submodule.Quotient.mk (x : ⋀[R]^(i + j) M) := by
  rw [← (hfg.exteriorPowerGradedMap_injective hf hg i j).eq_iff,
    exteriorPowerGradedMap_exteriorPowerGradedComponent, eq_comm]

/-- The component of the extension filtration sends `f a ∧ b` to `a ⊗ g b`. -/
@[simp]
theorem exteriorPowerGradedComponent_exteriorPowerWedge_tmul [Module.Projective R M'']
    (hfg : Function.Exact f g) (hf : Function.Injective f) (hg : Function.Surjective g) {i j : ℕ}
    (a : ⋀[R]^i M') (b : ⋀[R]^j M)
    (h : f.exteriorPowerWedge i j (a ⊗ₜ b) ∈
      (LinearMap.range f).exteriorPowerFiltration (i + j) i) :
    hfg.exteriorPowerGradedComponent hf hg i j ⟨f.exteriorPowerWedge i j (a ⊗ₜ b), h⟩ =
      a ⊗ₜ exteriorPower.map j g b :=
  (hfg.exteriorPowerGradedComponent_eq_iff hf hg).mpr (by simp)

/-- The component of the extension filtration maps `Fⁱ` onto `⋀ⁱ M' ⊗ ⋀ʲ M''`. -/
theorem exteriorPowerGradedComponent_surjective [Module.Projective R M'']
    (hfg : Function.Exact f g) (hf : Function.Injective f) (hg : Function.Surjective g)
    (i j : ℕ) : Function.Surjective (hfg.exteriorPowerGradedComponent hf hg i j) := by
  rw [exteriorPowerGradedComponent, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
  exact (LinearEquiv.surjective _).comp (LinearMap.submoduleMap_surjective _ _)

/-- The kernel of the component of the extension filtration on `Fⁱ` is `Fⁱ⁺¹`, as a submodule of
`Fⁱ`. -/
theorem ker_exteriorPowerGradedComponent [Module.Projective R M''] (hfg : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g) (i j : ℕ) :
    LinearMap.ker (hfg.exteriorPowerGradedComponent hf hg i j) =
      ((LinearMap.range f).exteriorPowerFiltration (i + j) (i + 1)).submoduleOf
        ((LinearMap.range f).exteriorPowerFiltration (i + j) i) := by
  rw [exteriorPowerGradedComponent, LinearEquiv.ker_comp, LinearMap.ker_submoduleMap, ker_mkQ]

/-- **Naturality of the graded pieces.** For a morphism `(α, β, γ)` of exact sequences
`M' → M → M'' → 0` and `N' → N → N'' → 0`, the map `⋀ⁱ⁺ʲ β` on the quotients by `Fⁱ⁺¹` intertwines
the canonical maps of the graded pieces with `⋀ⁱ α ⊗ ⋀ʲ γ`. -/
theorem mapQ_comp_exteriorPowerGradedMap {N N' N'' : Type*} [AddCommGroup N] [Module R N]
    [AddCommGroup N'] [Module R N'] [AddCommGroup N''] [Module R N''] {f₂ : N' →ₗ[R] N}
    {g₂ : N →ₗ[R] N''} (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (hfg₂ : Function.Exact f₂ g₂) (hg₂ : Function.Surjective g₂) {α : M' →ₗ[R] N'}
    {β : M →ₗ[R] N} {γ : M'' →ₗ[R] N''} (h₁ : β ∘ₗ f = f₂ ∘ₗ α) (h₂ : g₂ ∘ₗ β = γ ∘ₗ g)
    (i j : ℕ) :
    mapQ _ _ (exteriorPower.map (i + j) β) (map_le_iff_le_comap.mp
        (map_exteriorPowerFiltration_le (LinearMap.range f) β (N₂ := LinearMap.range f₂)
          (fun _ ⟨y, hy⟩ ↦ ⟨α y, hy ▸ (LinearMap.congr_fun h₁ y).symm⟩)
          _ _)) ∘ₗ
        hfg.exteriorPowerGradedMap hg i j =
      hfg₂.exteriorPowerGradedMap hg₂ i j ∘ₗ
        TensorProduct.map (exteriorPower.map i α) (exteriorPower.map j γ) := by
  refine (LinearMap.cancel_right (LinearMap.lTensor_surjective (⋀[R]^i M')
    (exteriorPower.map_surjective (n := j) hg))).mp (TensorProduct.ext' fun a b ↦ ?_)
  have hβ := LinearMap.congr_fun (LinearMap.map_comp_exteriorPowerWedge h₁ i j) (a ⊗ₜ b)
  have hγ : exteriorPower.map j γ (exteriorPower.map j g b) =
      exteriorPower.map j g₂ (exteriorPower.map j β b) := by
    simpa [exteriorPower.map_comp] using
      (LinearMap.congr_fun (congrArg (exteriorPower.map j) h₂) b).symm
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul] at hβ
  simp [hβ, hγ]

end Function.Exact

/-! ### Unipotent endomorphisms of an exact sequence -/

namespace TauCeti.exteriorPower

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

/-- Let `M → N → P → 0` be an exact sequence, with maps `f` and `q`, such that `⋀ⁿ⁺¹ f = 0` and
`⋀ʳ⁺¹ P = 0`; for instance, `M` and `P` finite projective of constant ranks `n` and `r`. The map `f`
need not be injective. An endomorphism `β` of `N` that fixes the image of `f` pointwise and induces
the identity of `P` acts as the identity on `⋀ⁿ⁺ʳ N`. -/
theorem map_eq_id_of_exact_of_surjective {n r : ℕ} {f : M →ₗ[R] N}
    (hf : _root_.exteriorPower.map (n + 1) f = 0) [Subsingleton (⋀[R]^(r + 1) P)]
    {q : N →ₗ[R] P} (he : Function.Exact f q) (hq : Function.Surjective q) (β : N →ₗ[R] N)
    (hβf : ∀ x, β (f x) = f x) (hqβ : ∀ y, q (β y) = q y) :
    _root_.exteriorPower.map (n + r) β = LinearMap.id := by
  refine (LinearMap.cancel_right (he.exteriorPowerWedge_surjective hq n)).1
    (linearMap_ext_tmul_ιMulti fun v z ↦ ?_)
  have hβ : β ∘ Fin.append (f ∘ v) z = Fin.append (f ∘ v) (β ∘ z) := by
    rw [Fin.comp_append, show β ∘ f ∘ v = f ∘ v from funext fun i ↦ hβf (v i)]
  simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.exteriorPowerWedge_tmul_ιMulti,
    _root_.exteriorPower.map_apply_ιMulti, hβ]
  exact f.ιMulti_append_eq_of_sub_mem_range hf v fun j ↦ (he _).1 (by
    rw [map_sub, Function.comp_apply, hqβ, sub_self])

end TauCeti.exteriorPower
