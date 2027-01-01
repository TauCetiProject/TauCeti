/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.PositiveMonoid
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.DiscreteValuationRing
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Data.Fin.StrictAnti
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DoubleCoset
import TauCeti.Order.Monotone.Factorization

/-!
# The exponent map and the weight characters of the positive parahoric monoid

Let `O` be a discrete valuation ring with fraction field `L`, `π` a uniformizer of `O` and `ϖ` its
image in `Lˣ`. Let `b : I → β` rank the indices of square matrices into blocks, and let `K` be an
ideal of `O` in its Jacobson radical (that is, in its maximal ideal), so that `𝒬 = P_b(⊤, K)` is
the parahoric of matrices over `O` that are block upper triangular modulo `K`. Every element `g` of
the positive parahoric monoid `TauCeti.positiveParahoricMonoid b K ϖ` lies in a double coset
`𝒬 ν_a(ϖ) 𝒬` with `a` antitone (`TauCeti.mem_positiveParahoricMonoid_iff`).

The exponents `a ∘ b : I → ℤ`, the power of `ϖ` in each row of `ν_a(ϖ)`, are determined by `g`.
Indeed `g` already determines its double coset under the larger group `GL_I(O)`, and listing the
indices block by block turns the antitone `a ∘ b` into a monotone vector, which the Cartan
decomposition of `GL_I(L)` determines
(`TauCeti.eq_of_monotone_of_mem_doubleCoset_diagGL_zpow`). Together with the monoid property
`ν_a(ϖ) 𝒬 ν_{a'}(ϖ) ⊆ 𝒬 ν_{a + a'}(ϖ) 𝒬`, this makes `g ↦ a ∘ b` a monoid homomorphism, the
**exponent map** `TauCeti.positiveParahoricExponent`, with values in `Multiplicative (I → ℤ)`. Its
fibres are exactly the double cosets `𝒬 ν_a(ϖ) 𝒬`; in particular its kernel is `𝒬`.

Pairing the exponents with weights gives characters of the monoid. For units `u τ` of a
commutative group `G` and integer weight rows `μ τ : I → ℤ`, indexed by a finite type `T`,
`TauCeti.positiveParahoricCharacter u μ` sends `g` to `∏_τ u_τ ^ ⟨e(g), μ_τ⟩`. It is trivial on
`𝒬` and sends `ν_a(ϖ)` to `∏_τ u_τ ^ ⟨a ∘ b, μ_τ⟩`. For the embeddings `τ` of the local field into
a coefficient field `E`, `u τ = τ(ϖ)` in `Eˣ`, and `μ τ = w₀ λ_τ`, the transform of a dual Weyl
weight `λ_τ` by the longest Weyl element `w₀` (the row `i ↦ λ_τ (w₀⁻¹ i)`), this is the
lowest-weight scaling character of Caraiani–Newton, by which the action of the monoid on an
integral coefficient lattice is rescaled.

## Main definitions

* `TauCeti.positiveParahoricExponent`: the exponent map from the positive parahoric monoid to
  `Multiplicative (I → ℤ)`.
* `TauCeti.positiveParahoricCharacter u μ`: the character `g ↦ ∏_τ u_τ ^ ⟨e(g), μ_τ⟩`.

## Main results

* `TauCeti.range_map_mul_positiveCocharacterSubmonoid_mul_range_map_eq_univ`: the Cartan
  decomposition `GL_I(L) = GL_I(O) S GL_I(O)`, with `S` the monoid of the `ν_a(ϖ)` for `a` antitone,
  if `b` is injective.
* `TauCeti.comp_eq_of_mem_doubleCoset_blockCocharacter`: if `g ∈ GL_I(L)` lies in the `GL_I(O)`
  double cosets of `ν_a(ϖ)` and `ν_{a'}(ϖ)` with `a`, `a'` antitone, then `a ∘ b = a' ∘ b`.
* `TauCeti.positiveParahoricExponent_eq_ofAdd`: the exponent of `q₁ ν_a(ϖ) q₂` is `a ∘ b`.
* `TauCeti.positiveParahoricExponent_eq_ofAdd_iff`: the fibre of `a ∘ b` is `𝒬 ν_a(ϖ) 𝒬`.
* `TauCeti.positiveParahoricExponent_eq_of_mem_doubleCoset`: the exponent map is constant on the
  double cosets of `𝒬`.
* `TauCeti.positiveParahoricExponent_eq_one_iff`: the kernel of the exponent map is `𝒬`.
* `TauCeti.positiveParahoricCharacter_eq`, `TauCeti.positiveParahoricCharacter_map`: the values
  of the weight character on `𝒬 ν_a(ϖ) 𝒬` and on `𝒬`.

## References

* A. Caraiani and J. Newton, *On the modularity of elliptic curves over imaginary quadratic
  fields*, §2.1.13 (the monoids `Δ^Q`, with a tilde, and the lowest-weight characters `α`) and
  Lemma 2.1.15 (the monoid property).
* I. G. Macdonald, *Spherical Functions on a Group of p-adic Type*, Ramanujan Institute (1971),
  Chapter II, §2.6, for the Cartan decomposition.
-/

public section

open Matrix DoubleCoset
open scoped Pointwise

namespace TauCeti

variable {O L I β : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L]
  [Algebra O L] [IsFractionRing O L] [Fintype I] [DecidableEq I] [LinearOrder β] {b : I → β}
  {π : O} {ϖ : Lˣ}

/-! ### The Cartan decomposition and uniqueness of the exponents -/

/-- **The Cartan decomposition with an ordered set of exponents.** Let the injective map `b` order
the indices, and let `ϖ` be the image of a uniformizer. Then `GL_I(L) = GL_I(O) S GL_I(O)` for the
monoid `S` of the diagonal matrices with entries `ϖ ^ a (b i)`, where `a` is antitone. -/
theorem range_map_mul_positiveCocharacterSubmonoid_mul_range_map_eq_univ (hb : Function.Injective b)
    (hπ : Irreducible π) (hϖ : algebraMap O L π = ϖ) :
    ((GeneralLinearGroup.map (n := I) (algebraMap O L)).range : Set (GL I L)) *
      (positiveCocharacterSubmonoid b ϖ : Set (GL I L)) *
        ((GeneralLinearGroup.map (n := I) (algebraMap O L)).range : Set (GL I L)) = Set.univ := by
  refine Set.eq_univ_of_forall fun g ↦ ?_
  -- Enumerate the indices so that `b` is decreasing.
  let e₀ := (Fintype.equivFin I).symm
  let e := (Tuple.sortDesc (b ∘ e₀)).trans e₀
  have he : StrictAnti (b ∘ e) := (hb.comp e₀.injective).strictAnti_sortDesc
  obtain ⟨a, ha, hg⟩ :=
    exists_monotone_mem_doubleCoset_diagGL_zpow hπ hϖ (GeneralLinearGroup.reindex L e.symm g)
  obtain ⟨a', ha', haa'⟩ := (exists_antitone_comp_eq_iff (b := b) (e := a ∘ e.symm)).2
    fun i j hij ↦ ha (he.le_iff_ge.1 (by simpa using hij))
  replace hg := GeneralLinearGroup.reindex_mem_doubleCoset_diagonal e (algebraMap O L) hg
  rw [← GeneralLinearGroup.symm_reindex, MulEquiv.apply_symm_apply] at hg
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_doubleCoset.1 hg
  refine Set.mul_mem_mul (Set.mul_mem_mul hx ?_) hy
  have h : blockCocharacter b ϖ a' =
      GeneralLinearGroup.diagonal ((fun i ↦ ϖ ^ a i) ∘ e.symm) := by
    rw [blockCocharacter_def]
    exact congrArg _ (funext fun i ↦ congrArg (ϖ ^ ·) (congrFun haa' i))
  exact h ▸ ϖ.blockCocharacter_mem_positiveCocharacterSubmonoid ha'

/-- **Uniqueness of the exponents of a block-central double coset.** If `g ∈ GL_I(L)` lies in the
`GL_I(O)` double cosets of `ν_a(ϖ)` and of `ν_{a'}(ϖ)`, with `a` and `a'` antitone and `ϖ` the image
of a uniformizer, then `a` and `a'` agree on every block: `a ∘ b = a' ∘ b`. -/
theorem comp_eq_of_mem_doubleCoset_blockCocharacter (hπ : Irreducible π)
    (hϖ : algebraMap O L π = ϖ) {a a' : β → ℤ} (ha : Antitone a) (ha' : Antitone a')
    {g : GL I L}
    (hg : g ∈ doubleCoset (blockCocharacter b ϖ a)
      (GeneralLinearGroup.map (n := I) (algebraMap O L)).range
      (GeneralLinearGroup.map (n := I) (algebraMap O L)).range)
    (hg' : g ∈ doubleCoset (blockCocharacter b ϖ a')
      (GeneralLinearGroup.map (n := I) (algebraMap O L)).range
      (GeneralLinearGroup.map (n := I) (algebraMap O L)).range) :
    a ∘ b = a' ∘ b := by
  -- List the indices block by block: then `b ∘ σ` is antitone, so `a ∘ b ∘ σ` is monotone.
  set σ : Fin (Fintype.card I) ≃ I :=
    (Tuple.sortDesc (b ∘ (Fintype.equivFin I).symm)).trans (Fintype.equivFin I).symm
  have hσ : Antitone (b ∘ σ) := Tuple.antitone_sortDesc (b ∘ (Fintype.equivFin I).symm)
  -- Reindexing along `σ` preserves the integral points and turns `ν_c(ϖ)` into the diagonal
  -- matrix `diag(ϖ ^ c (b (σ j)))`.
  have hreindex (c : β → ℤ) (hc : g ∈ doubleCoset (blockCocharacter b ϖ c)
      (GeneralLinearGroup.map (n := I) (algebraMap O L)).range
      (GeneralLinearGroup.map (n := I) (algebraMap O L)).range) :
      GeneralLinearGroup.reindex L σ.symm g ∈ doubleCoset (GeneralLinearGroup.diagonal fun j ↦
          ϖ ^ (c ∘ b ∘ σ) j)
        (GeneralLinearGroup.map (n := Fin (Fintype.card I)) (algebraMap O L)).range
        (GeneralLinearGroup.map (n := Fin (Fintype.card I)) (algebraMap O L)).range := by
    have := GeneralLinearGroup.reindex_mem_doubleCoset_map_range σ.symm (algebraMap O L) hc
    rwa [reindex_blockCocharacter, Equiv.symm_symm, blockCocharacter_def] at this
  have h := eq_of_monotone_of_mem_doubleCoset_diagGL_zpow hπ hϖ (ha.comp hσ) (ha'.comp hσ)
    (hreindex a hg) (hreindex a' hg')
  funext i
  simpa using congrFun h (σ.symm i)

/-- Two presentations `q₁ ν_a(ϖ) q₂ = q₁' ν_{a'}(ϖ) q₂'` with integral `qᵢ`, `qᵢ'` and antitone `a`,
`a'` have the same exponents. -/
private theorem comp_eq_of_map_mul_blockCocharacter_mul_map_eq (hπ : Irreducible π)
    (hϖ : algebraMap O L π = ϖ) {a a' : β → ℤ} (ha : Antitone a) (ha' : Antitone a')
    {q₁ q₂ q₁' q₂' : GL I O}
    (h : GeneralLinearGroup.map (algebraMap O L) q₁ * blockCocharacter b ϖ a *
        GeneralLinearGroup.map (algebraMap O L) q₂ =
      GeneralLinearGroup.map (algebraMap O L) q₁' * blockCocharacter b ϖ a' *
        GeneralLinearGroup.map (algebraMap O L) q₂') :
    a ∘ b = a' ∘ b :=
  comp_eq_of_mem_doubleCoset_blockCocharacter hπ hϖ ha ha'
    (mem_doubleCoset.mpr ⟨_, ⟨q₁, rfl⟩, _, ⟨q₂, rfl⟩, rfl⟩)
    (mem_doubleCoset.mpr ⟨_, ⟨q₁', rfl⟩, _, ⟨q₂', rfl⟩, h⟩)

/-! ### The exponent map -/

variable {K : Ideal O}

omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O L] in
/-- An element of the positive parahoric monoid lies in a double coset `𝒬 ν_a(ϖ) 𝒬` with `a`
antitone; the exponent `a` comes first, so that it can be chosen. -/
private theorem exists_antitone_map_mul_blockCocharacter_mul_map_eq (hK : K ≤ Ring.jacobson O)
    (hϖ : algebraMap O L π = ϖ) (g : positiveParahoricMonoid b K ϖ) :
    ∃ a : β → ℤ, Antitone a ∧ ∃ q₁ ∈ blockCongruenceSubgroup b ⊤ K,
      ∃ q₂ ∈ blockCongruenceSubgroup b ⊤ K,
        GeneralLinearGroup.map (algebraMap O L) q₁ * blockCocharacter b ϖ a *
          GeneralLinearGroup.map (algebraMap O L) q₂ = g := by
  obtain ⟨q₁, hq₁, q₂, hq₂, a, ha, h⟩ := (mem_positiveParahoricMonoid_iff hK hϖ).mp g.property
  exact ⟨a, ha, q₁, hq₁, q₂, hq₂, h⟩

/-- The chosen exponent of `g` is the exponent of any presentation `g = q₁ ν_a(ϖ) q₂`. -/
private theorem choose_comp_eq (hK : K ≤ Ring.jacobson O) (hπ : Irreducible π)
    (hϖ : algebraMap O L π = ϖ) {g : positiveParahoricMonoid b K ϖ} {q₁ q₂ : GL I O}
    {a : β → ℤ} (ha : Antitone a)
    (hg : GeneralLinearGroup.map (algebraMap O L) q₁ * blockCocharacter b ϖ a *
      GeneralLinearGroup.map (algebraMap O L) q₂ = g) :
    (exists_antitone_map_mul_blockCocharacter_mul_map_eq hK hϖ g).choose ∘ b = a ∘ b := by
  obtain ⟨hc, q₁', -, q₂', -, hc'⟩ :=
    (exists_antitone_map_mul_blockCocharacter_mul_map_eq hK hϖ g).choose_spec
  exact comp_eq_of_map_mul_blockCocharacter_mul_map_eq hπ hϖ hc ha (hc'.trans hg.symm)

variable (b K) in
/-- The **exponent map** of the positive parahoric monoid, for `K` in the Jacobson radical and `ϖ`
the image of a uniformizer `π`: it sends an element of the double coset `𝒬 ν_a(ϖ) 𝒬`, with `a`
antitone, to the exponents `a ∘ b : I → ℤ` of the rows of `ν_a(ϖ)`, which do not depend on the
choice of `a` (`TauCeti.positiveParahoricExponent_eq_ofAdd`). -/
noncomputable def positiveParahoricExponent (hK : K ≤ Ring.jacobson O) (hπ : Irreducible π)
    (hϖ : algebraMap O L π = ϖ) : positiveParahoricMonoid b K ϖ →* Multiplicative (I → ℤ) where
  toFun g := .ofAdd ((exists_antitone_map_mul_blockCocharacter_mul_map_eq hK hϖ g).choose ∘ b)
  map_one' := by
    rw [choose_comp_eq hK hπ hϖ (q₁ := 1) (q₂ := 1) (a := 0) antitone_const (by simp),
      Pi.zero_comp, ofAdd_zero]
  map_mul' g h := by
    obtain ⟨a, ha, q₁, -, q₂, hq₂, hg⟩ :=
      exists_antitone_map_mul_blockCocharacter_mul_map_eq hK hϖ g
    obtain ⟨a', ha', q₃, hq₃, q₄, -, hh⟩ :=
      exists_antitone_map_mul_blockCocharacter_mul_map_eq hK hϖ h
    obtain ⟨p₁, -, p₂, -, hp⟩ :=
      exists_blockCocharacter_mul_map_mul_blockCocharacter hK hϖ (mul_mem hq₂ hq₃) ha ha'
    have hgh : GeneralLinearGroup.map (algebraMap O L) (q₁ * p₁) * blockCocharacter b ϖ (a + a') *
        GeneralLinearGroup.map (algebraMap O L) (p₂ * q₄) = ↑(g * h) := by
      rw [Submonoid.coe_mul, ← hg, ← hh]
      have := congrArg (fun x ↦ GeneralLinearGroup.map (algebraMap O L) q₁ * x *
        GeneralLinearGroup.map (algebraMap O L) q₄) hp
      simp only [map_mul, mul_assoc] at this ⊢
      exact this.symm
    rw [choose_comp_eq hK hπ hϖ (a := a + a') (ha.add ha') hgh, choose_comp_eq hK hπ hϖ ha hg,
      choose_comp_eq hK hπ hϖ ha' hh, Pi.add_comp, ofAdd_add]

variable (hK : K ≤ Ring.jacobson O) (hπ : Irreducible π) (hϖ : algebraMap O L π = ϖ)

/-- The exponent of `q₁ ν_a(ϖ) q₂`, for integral `q₁`, `q₂` and antitone `a`, is `a ∘ b`. -/
theorem positiveParahoricExponent_eq_ofAdd {g : positiveParahoricMonoid b K ϖ} {q₁ q₂ : GL I O}
    {a : β → ℤ} (ha : Antitone a)
    (hg : GeneralLinearGroup.map (algebraMap O L) q₁ * blockCocharacter b ϖ a *
      GeneralLinearGroup.map (algebraMap O L) q₂ = g) :
    positiveParahoricExponent b K hK hπ hϖ g = .ofAdd (a ∘ b) :=
  congrArg Multiplicative.ofAdd (choose_comp_eq hK hπ hϖ ha hg)

/-- The exponent of `ν_a(ϖ)`, for antitone `a`, is `a ∘ b`. -/
@[simp]
theorem positiveParahoricExponent_blockCocharacter {a : β → ℤ} (ha : Antitone a) :
    positiveParahoricExponent b K hK hπ hϖ
        ⟨blockCocharacter b ϖ a, blockCocharacter_mem_positiveParahoricMonoid ϖ ha⟩ =
      .ofAdd (a ∘ b) :=
  positiveParahoricExponent_eq_ofAdd hK hπ hϖ (q₁ := 1) (q₂ := 1) ha (by simp)

/-- The elements of the parahoric `𝒬` have exponent zero. -/
@[simp]
theorem positiveParahoricExponent_map {q : GL I O} (hq : q ∈ blockCongruenceSubgroup b ⊤ K) :
    positiveParahoricExponent b K hK hπ hϖ
        ⟨GeneralLinearGroup.map (algebraMap O L) q, map_mem_positiveParahoricMonoid hq ϖ⟩ = 1 :=
  positiveParahoricExponent_eq_ofAdd hK hπ hϖ (q₁ := q) (q₂ := 1) (a := 0) antitone_const
    (by simp)

/-- **The fibres of the exponent map are the double cosets.** For antitone `a`, an element of the
positive parahoric monoid has exponent `a ∘ b` exactly when it lies in `𝒬 ν_a(ϖ) 𝒬`. -/
theorem positiveParahoricExponent_eq_ofAdd_iff {g : positiveParahoricMonoid b K ϖ} {a : β → ℤ}
    (ha : Antitone a) :
    positiveParahoricExponent b K hK hπ hϖ g = .ofAdd (a ∘ b) ↔
      ∃ q₁ ∈ blockCongruenceSubgroup b ⊤ K, ∃ q₂ ∈ blockCongruenceSubgroup b ⊤ K,
        GeneralLinearGroup.map (algebraMap O L) q₁ * blockCocharacter b ϖ a *
          GeneralLinearGroup.map (algebraMap O L) q₂ = g := by
  refine ⟨fun h ↦ ?_, fun ⟨q₁, _, q₂, _, hg⟩ ↦ positiveParahoricExponent_eq_ofAdd hK hπ hϖ ha hg⟩
  obtain ⟨a', ha', q₁, hq₁, q₂, hq₂, hg⟩ :=
    exists_antitone_map_mul_blockCocharacter_mul_map_eq hK hϖ g
  have hcomp : a' ∘ b = a ∘ b := by
    rw [← Multiplicative.ofAdd.injective.eq_iff, ← h,
      positiveParahoricExponent_eq_ofAdd hK hπ hϖ ha' hg]
  exact ⟨q₁, hq₁, q₂, hq₂, by rwa [← blockCocharacter_congr ϖ hcomp]⟩

/-- **The exponent map is constant on the double cosets of `𝒬`.** If `g'` lies in `𝒬 g 𝒬`, then
`g` and `g'` have the same exponent. -/
theorem positiveParahoricExponent_eq_of_mem_doubleCoset {g g' : positiveParahoricMonoid b K ϖ}
    (h : (g' : GL I L) ∈ doubleCoset (g : GL I L)
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))
      ((blockCongruenceSubgroup b ⊤ K).map (GeneralLinearGroup.map (algebraMap O L)))) :
    positiveParahoricExponent b K hK hπ hϖ g' = positiveParahoricExponent b K hK hπ hϖ g := by
  obtain ⟨a, ha, q₁, -, q₂, -, hg⟩ := exists_antitone_map_mul_blockCocharacter_mul_map_eq hK hϖ g
  obtain ⟨_, ⟨p₁, -, rfl⟩, _, ⟨p₂, -, rfl⟩, h'⟩ := mem_doubleCoset.mp h
  rw [positiveParahoricExponent_eq_ofAdd hK hπ hϖ ha hg,
    positiveParahoricExponent_eq_ofAdd hK hπ hϖ (q₁ := p₁ * q₁) (q₂ := q₂ * p₂) ha
      (by rw [h', ← hg]; simp only [map_mul, mul_assoc])]

/-- **The kernel of the exponent map is the parahoric `𝒬`.** -/
theorem positiveParahoricExponent_eq_one_iff {g : positiveParahoricMonoid b K ϖ} :
    positiveParahoricExponent b K hK hπ hϖ g = 1 ↔
      ∃ q ∈ blockCongruenceSubgroup b ⊤ K, GeneralLinearGroup.map (algebraMap O L) q = g := by
  have h := positiveParahoricExponent_eq_ofAdd_iff hK hπ hϖ (g := g) (a := 0) antitone_const
  simp only [Pi.zero_comp, ofAdd_zero, blockCocharacter_zero, mul_one] at h
  rw [h]
  refine ⟨fun ⟨q₁, hq₁, q₂, hq₂, hg⟩ ↦ ⟨q₁ * q₂, mul_mem hq₁ hq₂, by rwa [map_mul]⟩,
    fun ⟨q, hq, hg⟩ ↦ ⟨q, hq, 1, one_mem _, by rwa [map_one, mul_one]⟩⟩

/-! ### Weight characters -/

variable {G T : Type*} [CommGroup G] [Fintype T]

variable (b K) in
/-- The **weight character** of the positive parahoric monoid attached to units `u τ` of a
commutative group and integer weight rows `μ τ : I → ℤ`: it sends `g` to `∏_τ u_τ ^ ⟨e(g), μ_τ⟩`,
where `e` is the exponent map `TauCeti.positiveParahoricExponent`. For the embeddings `τ` of the
local field into a coefficient field `E`, `u τ = τ(ϖ)` and `μ τ` the transform of a dominant
weight by the longest Weyl element, this is the lowest-weight scaling character. -/
noncomputable def positiveParahoricCharacter (u : T → G) (μ : T → I → ℤ) :
    positiveParahoricMonoid b K ϖ →* G where
  toFun g := ∏ τ, u τ ^ ((positiveParahoricExponent b K hK hπ hϖ g).toAdd ⬝ᵥ μ τ)
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul, toAdd_mul, add_dotProduct, _root_.zpow_add, Finset.prod_mul_distrib]

theorem positiveParahoricCharacter_apply (u : T → G) (μ : T → I → ℤ)
    (g : positiveParahoricMonoid b K ϖ) :
    positiveParahoricCharacter b K hK hπ hϖ u μ g =
      ∏ τ, u τ ^ ((positiveParahoricExponent b K hK hπ hϖ g).toAdd ⬝ᵥ μ τ) :=
  (rfl)

/-- The weight character takes the value `∏_τ u_τ ^ ⟨a ∘ b, μ_τ⟩` on `q₁ ν_a(ϖ) q₂`, for integral
`q₁`, `q₂` and antitone `a`. -/
theorem positiveParahoricCharacter_eq (u : T → G) (μ : T → I → ℤ)
    {g : positiveParahoricMonoid b K ϖ} {q₁ q₂ : GL I O} {a : β → ℤ} (ha : Antitone a)
    (hg : GeneralLinearGroup.map (algebraMap O L) q₁ * blockCocharacter b ϖ a *
      GeneralLinearGroup.map (algebraMap O L) q₂ = g) :
    positiveParahoricCharacter b K hK hπ hϖ u μ g = ∏ τ, u τ ^ ((a ∘ b) ⬝ᵥ μ τ) := by
  rw [positiveParahoricCharacter_apply, positiveParahoricExponent_eq_ofAdd hK hπ hϖ ha hg,
    toAdd_ofAdd]

/-- The weight character sends `ν_a(ϖ)`, for antitone `a`, to `∏_τ u_τ ^ ⟨a ∘ b, μ_τ⟩`. -/
@[simp]
theorem positiveParahoricCharacter_blockCocharacter (u : T → G) (μ : T → I → ℤ) {a : β → ℤ}
    (ha : Antitone a) :
    positiveParahoricCharacter b K hK hπ hϖ u μ
        ⟨blockCocharacter b ϖ a, blockCocharacter_mem_positiveParahoricMonoid ϖ ha⟩ =
      ∏ τ, u τ ^ ((a ∘ b) ⬝ᵥ μ τ) := by
  rw [positiveParahoricCharacter_apply, positiveParahoricExponent_blockCocharacter hK hπ hϖ ha,
    toAdd_ofAdd]

/-- The weight character is trivial on the parahoric `𝒬`. -/
@[simp]
theorem positiveParahoricCharacter_map (u : T → G) (μ : T → I → ℤ) {q : GL I O}
    (hq : q ∈ blockCongruenceSubgroup b ⊤ K) :
    positiveParahoricCharacter b K hK hπ hϖ u μ
        ⟨GeneralLinearGroup.map (algebraMap O L) q, map_mem_positiveParahoricMonoid hq ϖ⟩ = 1 := by
  simp [positiveParahoricCharacter_apply, hq]

/-- The weight character of the zero weights is trivial. -/
@[simp]
theorem positiveParahoricCharacter_zero (u : T → G) :
    positiveParahoricCharacter b K hK hπ hϖ u 0 = 1 := by
  ext g
  simp [positiveParahoricCharacter_apply]

end TauCeti
