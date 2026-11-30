/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Torus.TypeD
import TauCeti.Data.Matrix.Mul

/-!
# The type `D` structures of knot complements

Lipshitz, Ozsváth and Thurston compute the type `D` structure over the torus algebra of the
complement of a knot `K` in `S³` with framing `n` from its knot Floer complex `CFK⁻(K)`. Choose a
vertically simplified basis `ξ` and a horizontally simplified basis `η` of `CFK⁻(K)`: in the first
the vertical differential pairs the basis elements along *vertical arrows* `ξ s → ξ t` of lengths
`ℓ ≥ 1`, leaving one element `ξ₀` unpaired, and in the second the horizontal differential pairs
them along *horizontal arrows* `η s → η t`, leaving `η₀` unpaired. The type `D` structure then has
the generators `ξ` of the knot complex at the idempotent `ι₀` and the following chains at `ι₁`,
where an arrow `x → y` labelled `a` means that `a ⊗ y` is a term of `δ¹ x`, the points of the
genus-one pointed matched circle are `0, 1, 2, 3`, and `ρ₁, ρ₂, ρ₃, ρ₁₂, ρ₂₃, ρ₁₂₃` are the chords
of `TauCeti.LowDimTopology.Bordered.Torus.TypeD`.

* For each vertical arrow `ξ s → ξ t` of length `ℓ`, generators `κ₀, …, κ_{ℓ-1}` with
  `ξ s → κ₀` labelled `ρ₁`, `κ_{k+1} → κ_k` labelled `ρ₂₃` and `ξ t → κ_{ℓ-1}` labelled `ρ₁₂₃`.
* For each horizontal arrow `η s → η t` of length `ℓ`, generators `λ₀, …, λ_{ℓ-1}` with
  `η s → λ₀` labelled `ρ₃`, `λ_k → λ_{k+1}` labelled `ρ₂₃` and `λ_{ℓ-1} → η t` labelled `ρ₂`.
* The unstable chain `μ₀, …, μ_{m-1}`, `m = |n - 2τ(K)|`: if `n < 2τ`, arrows `ξ₀ → μ₀` labelled
  `ρ₁`, `μ_{j+1} → μ_j` labelled `ρ₂₃` and `η₀ → μ_{m-1}` labelled `ρ₃`; if `n = 2τ`, the single
  arrow `ξ₀ → η₀` labelled `ρ₁₂`; if `2τ < n`, arrows `ξ₀ → μ₀` labelled `ρ₁₂₃`, `μ_j → μ_{j+1}`
  labelled `ρ₂₃` and `μ_{m-1} → η₀` labelled `ρ₂`.

The two bases span the same module, related by an invertible matrix `P`, `η c = ∑ b, P c b • ξ b`;
the arrows into and out of the `η c` are written in the basis `ξ` through `P` and `P⁻¹`.

This file constructs this type `D` structure from such data (`TauCeti.SimplifiedKnotComplex`),
over any commutative ring. The data are abstract: they record arrows, a change of basis and an
integer `τ`, but not a differential, and nothing requires them to be the simplified bases of the
knot Floer complex of an actual knot or `τ` to be its invariant `τ(K)`. The structure equation
`δ * δ = 0` holds because the only nonzero products of chords of the torus algebra are
`ρ₁ ρ₂ = ρ₁₂`, `ρ₂ ρ₃ = ρ₂₃` and `ρ₁ ρ₂₃ = ρ₁₂ ρ₃ = ρ₁₂₃`. The chord `ρ₁` only leads to `κ₀` and
`μ₀`, out of which no coefficient leads; a coefficient `ρ₂` into some `η t`, or `ρ₁₂` into `η₀`,
followed by a coefficient `ρ₃` out of some `η s` contributes `(P P⁻¹) t s = 0`, because no
horizontal arrow ends where another starts and none starts or ends at `η₀`. So the construction
needs these conditions on the horizontal arrows and none on the vertical ones.

When the two bases coincide, the coefficients increase a height function, so the type `D`
structure is bounded and can be paired with any type `A` module, unless `2τ ≤ n` and `ξ₀ = η₀`.
That exception is genuine: for the unknot, with one generator `ξ₀ = η₀` and `τ = 0`, the framings
`-(n + 1)` and `0` give the chain `TauCeti.StrandsAlgebra.torusChainTypeD n` and the type `D`
structure `δ¹ x = ρ₁₂ ⊗ x` (`TauCeti.StrandsAlgebra.torusRho₁₂TypeD`) up to relabelling the
generators, and the positive framings give a cycle `x → μ₀ → ⋯ → μₙ → x` whose iterates never
vanish.

These are algebraic structures: identifying them with the type `D` structures of knot complements
defined by holomorphic curves is not part of this file.

## Main definitions

* `TauCeti.SimplifiedKnotComplex`: abstract simplified arrow data, the vertical and horizontal
  arrows, a change of basis between the two bases and an integer parameter `τ`, of the shape of a
  knot Floer complex in simplified bases.
* `TauCeti.SimplifiedKnotComplex.typeD`: the type `D` structure with framing `n` built from these
  data, on the generators `TauCeti.SimplifiedKnotComplex.Gen`.
* `TauCeti.SimplifiedKnotComplex.unknot`: the data of the knot Floer complex of the unknot.

## Main results

* `TauCeti.SimplifiedKnotComplex.typeD_coeff_inl_inl` and the neighbouring `typeD_coeff_*`
  lemmas: the coefficients of `δ¹` between the knot complex and the chains.
* `TauCeti.SimplifiedKnotComplex.isBounded_typeD`: the type `D` structure is bounded when the two
  bases coincide, unless `2τ ≤ n` and `ξ₀ = η₀`.
* `TauCeti.SimplifiedKnotComplex.exists_reindex_typeD_unknot_neg_eq_torusChainTypeD`,
  `TauCeti.SimplifiedKnotComplex.exists_reindex_typeD_unknot_zero_eq_torusRho₁₂TypeD`: the unknot
  complements with framings `-(n + 1)` and `0` are the existing solid-torus chains.
* `TauCeti.SimplifiedKnotComplex.not_isBounded_typeD_unknot`: the unknot complements with positive
  framing are not bounded.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 11 and Appendix A, Theorem A.11 (the type `D` structures of knot complements).
* J. Hom, *Bordered Heegaard Floer homology and the tau-invariant of cable knots*, J. Topol. **7**
  (2014), [arXiv:1202.1463](https://arxiv.org/abs/1202.1463), §2.4 (a restatement of the
  construction, whose conventions this file follows).
-/

public section

noncomputable section

namespace TauCeti

open PointedMatchedCircle StrandsAlgebra

/-- **Simplified arrow data with an integer parameter `τ`**, of the shape of a knot Floer complex in
simplified bases, from which the type `D` structure of a knot complement is built
(`TauCeti.SimplifiedKnotComplex.typeD`): a basis `ξ` indexed by `G`, the vertical arrows
`ξ s → ξ t` indexed by `V` and the horizontal arrows `η s → η t` indexed by `H`, with their
lengths, the elements `ξ₀` and `η₀`, the change of basis from `η` to `ξ` and an integer `τ`.

The data are abstract: only the conditions on the horizontal arrows that the structure equation of
the type `D` structure uses are imposed. There is no differential, vertical arrows may share
endpoints or have length `0`, `ξ₀` may be an endpoint of a vertical arrow, and `τ` is any integer;
that the data are the simplified bases of the knot Floer complex `CFK⁻(K)` of a knot `K` and that
`τ = τ(K)` is not encoded. -/
structure SimplifiedKnotComplex (R : Type*) [CommRing R] (G V H : Type*) [Fintype G]
    [DecidableEq G] where
  /-- The change of basis: the horizontally simplified basis is `η c = ∑ b, basisChange c b • ξ b`
  in the vertically simplified basis `ξ`. -/
  basisChange : (Matrix G G R)ˣ
  /-- The source of each vertical arrow. -/
  vertSource : V → G
  /-- The target of each vertical arrow. -/
  vertTarget : V → G
  /-- The length of each vertical arrow. -/
  vertLength : V → ℕ
  /-- The source of each horizontal arrow. -/
  horizSource : H → G
  /-- The target of each horizontal arrow. -/
  horizTarget : H → G
  /-- The length of each horizontal arrow. -/
  horizLength : H → ℕ
  /-- The element `ξ₀` of the basis `ξ` at which the unstable chain starts; for a knot Floer
  complex, the element left unpaired by the vertical arrows. -/
  vertUnpaired : G
  /-- The element `η₀` of the basis `η` at which the unstable chain ends, left unpaired by the
  horizontal arrows. -/
  horizUnpaired : G
  /-- An integer parameter `τ`, which determines the unstable chain; for the knot Floer complex of
  a knot `K` it is meant to be the invariant `τ(K)`, which is not encoded. -/
  tau : ℤ
  /-- No horizontal arrow ends where a horizontal arrow starts. -/
  horizTarget_ne_horizSource (h h' : H) : horizTarget h ≠ horizSource h'
  /-- No horizontal arrow starts at `η₀`. -/
  horizSource_ne_horizUnpaired (h : H) : horizSource h ≠ horizUnpaired
  /-- No horizontal arrow ends at `η₀`. -/
  horizTarget_ne_horizUnpaired (h : H) : horizTarget h ≠ horizUnpaired

namespace SimplifiedKnotComplex

variable {R : Type*} [CommRing R] {G V H : Type*} [Fintype G] [DecidableEq G] [Fintype V]
  [DecidableEq V] [Fintype H] [DecidableEq H] (C : SimplifiedKnotComplex R G V H) (n : ℤ)

/-- The generators of the type `D` structure of the complement with framing `n`: the basis `ξ` of
the knot complex, the chains `κ₀, …, κ_{ℓ-1}` of the vertical arrows and `λ₀, …, λ_{ℓ-1}` of the
horizontal arrows, and the unstable chain `μ₀, …, μ_{m-1}`, `m = |n - 2τ|`. -/
abbrev Gen : Type _ :=
  G ⊕ (Σ v, Fin (C.vertLength v)) ⊕ (Σ h, Fin (C.horizLength h)) ⊕ Fin (n - 2 * C.tau).natAbs

/-- The coefficients of `ρ₁`. -/
private def mat₁ : Matrix (C.Gen n) (C.Gen n) R := Matrix.of fun
  | .inl a, .inr (.inl ⟨v, k⟩) => if a = C.vertSource v ∧ (k : ℕ) = 0 then 1 else 0
  | .inl a, .inr (.inr (.inr j)) =>
    if n < 2 * C.tau ∧ a = C.vertUnpaired ∧ (j : ℕ) = 0 then 1 else 0
  | _, _ => 0

/-- The coefficients of `ρ₂`. -/
private def mat₂ : Matrix (C.Gen n) (C.Gen n) R := Matrix.of fun
  | .inr (.inr (.inl ⟨h, k⟩)), .inl b =>
    if (k : ℕ) + 1 = C.horizLength h then (C.basisChange : Matrix G G R) (C.horizTarget h) b
    else 0
  | .inr (.inr (.inr j)), .inl b =>
    if 2 * C.tau < n ∧ (j : ℕ) + 1 = (n - 2 * C.tau).natAbs then
      (C.basisChange : Matrix G G R) C.horizUnpaired b
    else 0
  | _, _ => 0

/-- The coefficients of `ρ₃`. -/
private def mat₃ : Matrix (C.Gen n) (C.Gen n) R := Matrix.of fun
  | .inl a, .inr (.inr (.inl ⟨h, k⟩)) =>
    if (k : ℕ) = 0 then (↑C.basisChange⁻¹ : Matrix G G R) a (C.horizSource h) else 0
  | .inl a, .inr (.inr (.inr j)) =>
    if n < 2 * C.tau ∧ (j : ℕ) + 1 = (n - 2 * C.tau).natAbs then
      (↑C.basisChange⁻¹ : Matrix G G R) a C.horizUnpaired
    else 0
  | _, _ => 0

/-- The coefficients of `ρ₁₂`. -/
private def mat₁₂ : Matrix (C.Gen n) (C.Gen n) R := Matrix.of fun
  | .inl a, .inl b =>
    if n = 2 * C.tau ∧ a = C.vertUnpaired then (C.basisChange : Matrix G G R) C.horizUnpaired b
    else 0
  | _, _ => 0

/-- The coefficients of `ρ₂₃`. -/
private def mat₂₃ : Matrix (C.Gen n) (C.Gen n) R := Matrix.of fun
  | .inr (.inl ⟨v, k⟩), .inr (.inl ⟨v', k'⟩) => if v = v' ∧ (k : ℕ) = k' + 1 then 1 else 0
  | .inr (.inr (.inl ⟨h, k⟩)), .inr (.inr (.inl ⟨h', k'⟩)) =>
    if h = h' ∧ (k' : ℕ) = k + 1 then 1 else 0
  | .inr (.inr (.inr j)), .inr (.inr (.inr j')) =>
    if n < 2 * C.tau ∧ (j : ℕ) = j' + 1 ∨ 2 * C.tau < n ∧ (j' : ℕ) = j + 1 then 1 else 0
  | _, _ => 0

/-- The coefficients of `ρ₁₂₃`. -/
private def mat₁₂₃ : Matrix (C.Gen n) (C.Gen n) R := Matrix.of fun
  | .inl a, .inr (.inl ⟨v, k⟩) =>
    if a = C.vertTarget v ∧ (k : ℕ) + 1 = C.vertLength v then 1 else 0
  | .inl a, .inr (.inr (.inr j)) =>
    if 2 * C.tau < n ∧ a = C.vertUnpaired ∧ (j : ℕ) = 0 then 1 else 0
  | _, _ => 0

omit [DecidableEq V] [DecidableEq H] in
/-- Through a chain generator, `ρ₁` is never followed by `ρ₂`. -/
private theorem mat₁_mul_mat₂ : mat₁ C n * mat₂ C n = 0 := by
  ext x z
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  rcases x with a | ⟨v, k⟩ | ⟨h, k⟩ | j <;> rcases y with b | ⟨v', k'⟩ | ⟨h', k'⟩ | j' <;>
    rcases z with c | ⟨v'', k''⟩ | ⟨h'', k''⟩ | j'' <;>
    simp only [mat₁, mat₂, Matrix.of_apply] <;> (try split_ifs) <;> first | omega | simp

/-- Through a chain generator, `ρ₁` is never followed by `ρ₂₃`. -/
private theorem mat₁_mul_mat₂₃ : mat₁ C n * mat₂₃ C n = 0 := by
  ext x z
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  rcases x with a | ⟨v, k⟩ | ⟨h, k⟩ | j <;> rcases y with b | ⟨v', k'⟩ | ⟨h', k'⟩ | j' <;>
    rcases z with c | ⟨v'', k''⟩ | ⟨h'', k''⟩ | j'' <;>
    simp only [mat₁, mat₂₃, Matrix.of_apply] <;> (try split_ifs) <;> first | omega | simp

omit [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] in
/-- The products `∑ b, P c b * P⁻¹ b d` of the change of basis with its inverse vanish for
`c ≠ d`. -/
private theorem sum_basisChange_mul_inv {c d : G} (hcd : c ≠ d) :
    ∑ b, (C.basisChange : Matrix G G R) c b * (↑C.basisChange⁻¹ : Matrix G G R) b d = 0 := by
  rw [← Matrix.mul_apply, Units.mul_inv, Matrix.one_apply_ne hcd]

omit [DecidableEq V] [DecidableEq H] in
/-- Through a generator of the knot complex, `ρ₁₂` is never followed by `ρ₃`: the unstable chain
of framing `2τ` ends at `η₀`, where no horizontal arrow starts. -/
private theorem mat₁₂_mul_mat₃ : mat₁₂ C n * mat₃ C n = 0 := by
  ext x z
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.zero_apply]
  rcases x with a | x
  · rcases z with c | ⟨v, k⟩ | ⟨h, k⟩ | j
    · simp [mat₃]
    · simp [mat₃]
    · by_cases hk : (k : ℕ) = 0
      · simp only [mat₁₂, mat₃, Matrix.of_apply, hk, ↓reduceIte]
        split_ifs
        · simp [sum_basisChange_mul_inv C (C.horizSource_ne_horizUnpaired h).symm]
        · simp
      · simp [mat₃, hk]
    · simp only [mat₁₂, mat₃, Matrix.of_apply]
      split_ifs <;> first | omega | simp
  · simp [mat₁₂]

omit [DecidableEq V] [DecidableEq H] in
/-- Through a generator of the knot complex, `ρ₂` is never followed by `ρ₃`: horizontal arrows end
where no horizontal arrow starts. -/
private theorem mat₂_mul_mat₃ : mat₂ C n * mat₃ C n = 0 := by
  ext x z
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.zero_apply]
  rcases x with a | ⟨v, k⟩ | ⟨h, k⟩ | j
  · simp [mat₂]
  · simp [mat₂]
  · rcases z with c | ⟨v', k'⟩ | ⟨h', k'⟩ | j'
    · simp [mat₃]
    · simp [mat₃]
    · simp only [mat₂, mat₃, Matrix.of_apply]
      split_ifs
      · simp [sum_basisChange_mul_inv C (C.horizTarget_ne_horizSource h h')]
      all_goals simp
    · simp only [mat₂, mat₃, Matrix.of_apply]
      split_ifs
      · simp [sum_basisChange_mul_inv C (C.horizTarget_ne_horizUnpaired h)]
      all_goals simp
  · rcases z with c | ⟨v', k'⟩ | ⟨h', k'⟩ | j'
    · simp [mat₃]
    · simp [mat₃]
    · simp only [mat₂, mat₃, Matrix.of_apply]
      split_ifs
      · simp [sum_basisChange_mul_inv C (C.horizSource_ne_horizUnpaired h').symm]
      all_goals simp
    · simp only [mat₂, mat₃, Matrix.of_apply]
      split_ifs <;> first | omega | simp

/-- **The type `D` structure with framing `n` of the arrow data**, over the torus algebra: the basis
`ξ` at `ι₀` and the chains at `ι₁`, with the coefficients of Lipshitz, Ozsváth and Thurston
described in the module docstring and computed by the `typeD_coeff_*` lemmas. When the data are
the simplified bases of `CFK⁻(K)` and `τ = τ(K)`, this is their type `D` structure of the
complement of `K`. -/
def typeD : TypeDStructure (matchedSummandDifferential R genusOne.pair 1)
    (oneStrandIdem R genusOne.pair) (C.Gen n) where
  idem := Sum.elim (fun _ ↦ Set.rangeFactorization genusOne.pair 0)
    fun _ ↦ Set.rangeFactorization genusOne.pair 1
  coeff := (mat₁ C n).map (· • oneStrandChord R genusOne.pair (by decide : (0 : Fin 4) < 1)) +
    (mat₂ C n).map (· • oneStrandChord R genusOne.pair (by decide : (1 : Fin 4) < 2)) +
    (mat₃ C n).map (· • oneStrandChord R genusOne.pair (by decide : (2 : Fin 4) < 3)) +
    (mat₁₂ C n).map (· • oneStrandChord R genusOne.pair (by decide : (0 : Fin 4) < 2)) +
    (mat₂₃ C n).map (· • oneStrandChord R genusOne.pair (by decide : (1 : Fin 4) < 3)) +
    (mat₁₂₃ C n).map (· • oneStrandChord R genusOne.pair (by decide : (0 : Fin 4) < 3))
  idem_mul_coeff x y := by
    rcases x with a | ⟨v, k⟩ | ⟨h, k⟩ | j <;> rcases y with b | ⟨v', k'⟩ | ⟨h', k'⟩ | j' <;>
      simp [mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃, mul_add, genusOne_pair_zero,
        genusOne_pair_one]
  coeff_mul_idem x y := by
    rcases x with a | ⟨v, k⟩ | ⟨h, k⟩ | j <;> rcases y with b | ⟨v', k'⟩ | ⟨h', k'⟩ | j' <;>
      simp [mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃, add_mul, genusOne_pair_zero,
        genusOne_pair_one, genusOne_pair_two, genusOne_pair_three]
  map_coeff_add_coeff_mul_coeff := by
    -- The torus algebra has no differential, and the only nonzero products of chords are
    -- `ρ₁ ρ₂ = ρ₁₂`, `ρ₂ ρ₃ = ρ₂₃` and `ρ₁ ρ₂₃ = ρ₁₂ ρ₃ = ρ₁₂₃`, whose coefficient matrices vanish.
    have hd (M : Matrix (C.Gen n) (C.Gen n) (matchedSummand R genusOne.pair 1)) :
        M.map (matchedSummandDifferential R genusOne.pair 1) = 0 := by
      ext
      simp
    rw [hd, zero_add]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.map_smul_mul_map_smul,
      oneStrandChord_mul_oneStrandChord, mat₁_mul_mat₂, mat₁_mul_mat₂₃, mat₁₂_mul_mat₃,
      mat₂_mul_mat₃,
      oneStrandChord_mul_oneStrandChord_of_ne _ _ _ (by decide : (1 : Fin 4) ≠ 0),
      oneStrandChord_mul_oneStrandChord_of_ne _ _ _ (by decide : (1 : Fin 4) ≠ 2),
      oneStrandChord_mul_oneStrandChord_of_ne _ _ _ (by decide : (2 : Fin 4) ≠ 0),
      oneStrandChord_mul_oneStrandChord_of_ne _ _ _ (by decide : (2 : Fin 4) ≠ 1),
      oneStrandChord_mul_oneStrandChord_of_ne _ _ _ (by decide : (3 : Fin 4) ≠ 0),
      oneStrandChord_mul_oneStrandChord_of_ne _ _ _ (by decide : (3 : Fin 4) ≠ 1),
      oneStrandChord_mul_oneStrandChord_of_ne _ _ _ (by decide : (3 : Fin 4) ≠ 2)]
    ext
    simp


@[simp]
theorem typeD_idem_inl (a : G) :
    (C.typeD n).idem (.inl a) = Set.rangeFactorization genusOne.pair 0 :=
  (rfl)

@[simp]
theorem typeD_idem_inr (x : (Σ v, Fin (C.vertLength v)) ⊕ (Σ h, Fin (C.horizLength h)) ⊕
    Fin (n - 2 * C.tau).natAbs) :
    (C.typeD n).idem (.inr x) = Set.rangeFactorization genusOne.pair 1 :=
  (rfl)

/-- The coefficient of `ξ b` in `δ¹ ξ a`: the unstable chain `ξ₀ → ρ₁₂ ⊗ η₀` of framing `2τ`. -/
@[simp]
theorem typeD_coeff_inl_inl (a b : G) :
    (C.typeD n).coeff (.inl a) (.inl b) =
      if n = 2 * C.tau ∧ a = C.vertUnpaired then
        (C.basisChange : Matrix G G R) C.horizUnpaired b •
          oneStrandChord R genusOne.pair (by decide : (0 : Fin 4) < 2)
      else 0 := by
  simp [typeD, mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃]

/-- The coefficients from the knot complex to the chain of a vertical arrow `ξ s → ξ t` of length
`ℓ`: `ξ s → ρ₁ ⊗ κ₀` and `ξ t → ρ₁₂₃ ⊗ κ_{ℓ-1}`. -/
@[simp]
theorem typeD_coeff_inl_vertChain (a : G) (v : V) (k : Fin (C.vertLength v)) :
    (C.typeD n).coeff (.inl a) (.inr (.inl ⟨v, k⟩)) =
      (if a = C.vertSource v ∧ (k : ℕ) = 0 then
        oneStrandChord R genusOne.pair (by decide : (0 : Fin 4) < 1) else 0) +
      if a = C.vertTarget v ∧ (k : ℕ) + 1 = C.vertLength v then
        oneStrandChord R genusOne.pair (by decide : (0 : Fin 4) < 3) else 0 := by
  simp [typeD, mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃]

/-- The coefficients along the chain of a vertical arrow: `κ_{k+1} → ρ₂₃ ⊗ κ_k`. -/
@[simp]
theorem typeD_coeff_vertChain_vertChain (v v' : V) (k : Fin (C.vertLength v))
    (k' : Fin (C.vertLength v')) :
    (C.typeD n).coeff (.inr (.inl ⟨v, k⟩)) (.inr (.inl ⟨v', k'⟩)) =
      if v = v' ∧ (k : ℕ) = k' + 1 then
        oneStrandChord R genusOne.pair (by decide : (1 : Fin 4) < 3) else 0 := by
  simp [typeD, mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃]

/-- The coefficients from the knot complex to the chain of a horizontal arrow `η s → η t`:
`η s → ρ₃ ⊗ λ₀`, written in the vertically simplified basis. -/
@[simp]
theorem typeD_coeff_inl_horizChain (a : G) (h : H) (k : Fin (C.horizLength h)) :
    (C.typeD n).coeff (.inl a) (.inr (.inr (.inl ⟨h, k⟩))) =
      if (k : ℕ) = 0 then
        (↑C.basisChange⁻¹ : Matrix G G R) a (C.horizSource h) •
          oneStrandChord R genusOne.pair (by decide : (2 : Fin 4) < 3)
      else 0 := by
  simp [typeD, mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃]

/-- The coefficients along the chain of a horizontal arrow: `λ_k → ρ₂₃ ⊗ λ_{k+1}`. -/
@[simp]
theorem typeD_coeff_horizChain_horizChain (h h' : H) (k : Fin (C.horizLength h))
    (k' : Fin (C.horizLength h')) :
    (C.typeD n).coeff (.inr (.inr (.inl ⟨h, k⟩))) (.inr (.inr (.inl ⟨h', k'⟩))) =
      if h = h' ∧ (k' : ℕ) = k + 1 then
        oneStrandChord R genusOne.pair (by decide : (1 : Fin 4) < 3) else 0 := by
  simp [typeD, mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃]

/-- The coefficients from the chain of a horizontal arrow `η s → η t` of length `ℓ` to the knot
complex: `λ_{ℓ-1} → ρ₂ ⊗ η t`, written in the vertically simplified basis. -/
@[simp]
theorem typeD_coeff_horizChain_inl (h : H) (k : Fin (C.horizLength h)) (b : G) :
    (C.typeD n).coeff (.inr (.inr (.inl ⟨h, k⟩))) (.inl b) =
      if (k : ℕ) + 1 = C.horizLength h then
        (C.basisChange : Matrix G G R) (C.horizTarget h) b •
          oneStrandChord R genusOne.pair (by decide : (1 : Fin 4) < 2)
      else 0 := by
  simp [typeD, mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃]

/-- The coefficients from the knot complex to the unstable chain `μ₀, …, μ_{m-1}`, `m = |n - 2τ|`:
`ξ₀ → ρ₁ ⊗ μ₀` and `η₀ → ρ₃ ⊗ μ_{m-1}` when `n < 2τ`, and `ξ₀ → ρ₁₂₃ ⊗ μ₀` when `2τ < n`. -/
@[simp]
theorem typeD_coeff_inl_unstableChain (a : G) (j : Fin (n - 2 * C.tau).natAbs) :
    (C.typeD n).coeff (.inl a) (.inr (.inr (.inr j))) =
      (if n < 2 * C.tau ∧ a = C.vertUnpaired ∧ (j : ℕ) = 0 then
        oneStrandChord R genusOne.pair (by decide : (0 : Fin 4) < 1) else 0) +
      (if n < 2 * C.tau ∧ (j : ℕ) + 1 = (n - 2 * C.tau).natAbs then
        (↑C.basisChange⁻¹ : Matrix G G R) a C.horizUnpaired •
          oneStrandChord R genusOne.pair (by decide : (2 : Fin 4) < 3)
      else 0) +
      if 2 * C.tau < n ∧ a = C.vertUnpaired ∧ (j : ℕ) = 0 then
        oneStrandChord R genusOne.pair (by decide : (0 : Fin 4) < 3) else 0 := by
  simp [typeD, mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃]

/-- The coefficients along the unstable chain: `μ_{j+1} → ρ₂₃ ⊗ μ_j` when `n < 2τ`, and
`μ_j → ρ₂₃ ⊗ μ_{j+1}` when `2τ < n`. -/
@[simp]
theorem typeD_coeff_unstableChain_unstableChain (j j' : Fin (n - 2 * C.tau).natAbs) :
    (C.typeD n).coeff (.inr (.inr (.inr j))) (.inr (.inr (.inr j'))) =
      if n < 2 * C.tau ∧ (j : ℕ) = j' + 1 ∨ 2 * C.tau < n ∧ (j' : ℕ) = j + 1 then
        oneStrandChord R genusOne.pair (by decide : (1 : Fin 4) < 3) else 0 := by
  simp [typeD, mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃]

/-- The coefficients from the unstable chain to the knot complex: `μ_{m-1} → ρ₂ ⊗ η₀` when
`2τ < n`. -/
@[simp]
theorem typeD_coeff_unstableChain_inl (j : Fin (n - 2 * C.tau).natAbs) (b : G) :
    (C.typeD n).coeff (.inr (.inr (.inr j))) (.inl b) =
      if 2 * C.tau < n ∧ (j : ℕ) + 1 = (n - 2 * C.tau).natAbs then
        (C.basisChange : Matrix G G R) C.horizUnpaired b •
          oneStrandChord R genusOne.pair (by decide : (1 : Fin 4) < 2)
      else 0 := by
  simp [typeD, mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃]

/-! There are no coefficients from one chain to another, nor from the vertical chains to the
knot complex. -/

@[simp]
theorem typeD_coeff_vertChain_inl (v : V) (k : Fin (C.vertLength v)) (b : G) :
    (C.typeD n).coeff (.inr (.inl ⟨v, k⟩)) (.inl b) = 0 := by
  simp [typeD, mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃]

@[simp]
theorem typeD_coeff_vertChain_horizChain (v : V) (k : Fin (C.vertLength v)) (h' : H)
    (k' : Fin (C.horizLength h')) :
    (C.typeD n).coeff (.inr (.inl ⟨v, k⟩)) (.inr (.inr (.inl ⟨h', k'⟩))) = 0 := by
  simp [typeD, mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃]

@[simp]
theorem typeD_coeff_vertChain_unstableChain (v : V) (k : Fin (C.vertLength v))
    (j' : Fin (n - 2 * C.tau).natAbs) :
    (C.typeD n).coeff (.inr (.inl ⟨v, k⟩)) (.inr (.inr (.inr j'))) = 0 := by
  simp [typeD, mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃]

@[simp]
theorem typeD_coeff_horizChain_vertChain (h : H) (k : Fin (C.horizLength h)) (v' : V)
    (k' : Fin (C.vertLength v')) :
    (C.typeD n).coeff (.inr (.inr (.inl ⟨h, k⟩))) (.inr (.inl ⟨v', k'⟩)) = 0 := by
  simp [typeD, mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃]

@[simp]
theorem typeD_coeff_horizChain_unstableChain (h : H) (k : Fin (C.horizLength h))
    (j' : Fin (n - 2 * C.tau).natAbs) :
    (C.typeD n).coeff (.inr (.inr (.inl ⟨h, k⟩))) (.inr (.inr (.inr j'))) = 0 := by
  simp [typeD, mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃]

@[simp]
theorem typeD_coeff_unstableChain_vertChain (j : Fin (n - 2 * C.tau).natAbs) (v' : V)
    (k' : Fin (C.vertLength v')) :
    (C.typeD n).coeff (.inr (.inr (.inr j))) (.inr (.inl ⟨v', k'⟩)) = 0 := by
  simp [typeD, mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃]

@[simp]
theorem typeD_coeff_unstableChain_horizChain (j : Fin (n - 2 * C.tau).natAbs) (h' : H)
    (k' : Fin (C.horizLength h')) :
    (C.typeD n).coeff (.inr (.inr (.inr j))) (.inr (.inr (.inl ⟨h', k'⟩))) = 0 := by
  simp [typeD, mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃]

/-! ### Boundedness -/

open scoped Classical in
/-- A height function on the generators which the coefficients increase when the two simplified
bases coincide. In increasing order: the sources of the horizontal arrows, the horizontal chains,
the other generators of the basis `ξ`, the unstable chain when `2τ < n`, `η₀`, and last the
vertical chains and the unstable chain when `n < 2τ`. -/
private def height : C.Gen n → ℕ
  | .inl a => if a ∈ Set.range C.horizSource then 0
      else if a = C.horizUnpaired then Finset.univ.sup C.horizLength + (n - 2 * C.tau).natAbs + 2
      else Finset.univ.sup C.horizLength + 1
  | .inr (.inl ⟨v, k⟩) =>
    Finset.univ.sup C.horizLength + (n - 2 * C.tau).natAbs + 3 + (C.vertLength v - k)
  | .inr (.inr (.inl ⟨_, k⟩)) => 1 + k
  | .inr (.inr (.inr j)) =>
    if 2 * C.tau < n then Finset.univ.sup C.horizLength + 2 + j
    else
      Finset.univ.sup C.horizLength + (n - 2 * C.tau).natAbs + 3 + ((n - 2 * C.tau).natAbs - 1 - j)

omit [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] in
private theorem horizUnpaired_notMem_range : C.horizUnpaired ∉ Set.range C.horizSource := by
  rintro ⟨h, hh⟩
  exact C.horizSource_ne_horizUnpaired h hh

omit [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] in
private theorem horizTarget_notMem_range (h : H) : C.horizTarget h ∉ Set.range C.horizSource := by
  rintro ⟨h', hh⟩
  exact C.horizTarget_ne_horizSource h h' hh.symm

omit [Fintype V] [DecidableEq V] [DecidableEq H] in
private theorem height_inl_le (a : G) :
    height C n (.inl a) ≤ Finset.univ.sup C.horizLength + (n - 2 * C.tau).natAbs + 2 := by
  simp only [height]
  split_ifs <;> omega

/-- The coefficients out of the knot complex increase the height. -/
private theorem height_inl_lt (hP : C.basisChange = 1)
    (h : n < 2 * C.tau ∨ C.vertUnpaired ≠ C.horizUnpaired) {a : G} {y : C.Gen n}
    (hy : (C.typeD n).coeff (.inl a) y ≠ 0) : height C n (.inl a) < height C n y := by
  have hη := C.horizUnpaired_notMem_range
  rcases y with b | ⟨v', k'⟩ | ⟨h', k'⟩ | j' <;>
    simp only [typeD_coeff_inl_inl, typeD_coeff_inl_vertChain, typeD_coeff_inl_horizChain,
      typeD_coeff_inl_unstableChain, hP, Units.val_one, inv_one, Matrix.one_apply, ne_eq,
      ite_smul, one_smul, zero_smul, ite_eq_right_iff, and_imp, not_imp] at hy
  · -- `ξ₀ → ρ₁₂ ⊗ η₀`, with `ξ₀ ≠ η₀`.
    obtain ⟨hn, rfl, rfl, -⟩ := hy
    have hξ : C.vertUnpaired ≠ C.horizUnpaired := h.resolve_left (by omega)
    simp only [height, hη, hξ, ↓reduceIte]
    split_ifs <;> omega
  · exact (height_inl_le C n a).trans_lt (by simp only [height]; omega)
  · -- `η s → ρ₃ ⊗ λ₀`
    obtain ⟨hk, rfl, -⟩ := hy
    simp only [height, Set.mem_range_self, ↓reduceIte]
    omega
  · rcases lt_trichotomy n (2 * C.tau) with hlt | heq | hgt
    · exact (height_inl_le C n a).trans_lt
        (by simp only [height, show ¬2 * C.tau < n by omega, ↓reduceIte]; omega)
    · exact absurd j'.isLt (by simp [heq])
    · -- `ξ₀ → ρ₁₂₃ ⊗ μ₀`, with `ξ₀ ≠ η₀`.
      simp only [show ¬n < 2 * C.tau by omega, false_and, ↓reduceIte, add_zero, zero_add] at hy
      obtain ⟨-, rfl, hj⟩ := (ite_ne_right_iff.mp hy).1
      have hξ : C.vertUnpaired ≠ C.horizUnpaired := h.resolve_left (by omega)
      simp only [height, hξ, hgt, ↓reduceIte]
      split_ifs <;> omega

/-- The coefficients out of the chains increase the height. -/
private theorem height_inr_lt (hP : C.basisChange = 1) {x y : C.Gen n} (hx : x.isRight)
    (hy : (C.typeD n).coeff x y ≠ 0) : height C n x < height C n y := by
  rcases x with a | ⟨v, k⟩ | ⟨h, k⟩ | j
  · simp at hx
  all_goals rcases y with b | ⟨v', k'⟩ | ⟨h', k'⟩ | j' <;>
    simp only [typeD_coeff_vertChain_inl, typeD_coeff_vertChain_vertChain,
      typeD_coeff_vertChain_horizChain, typeD_coeff_vertChain_unstableChain,
      typeD_coeff_horizChain_inl, typeD_coeff_horizChain_vertChain,
      typeD_coeff_horizChain_horizChain, typeD_coeff_horizChain_unstableChain,
      typeD_coeff_unstableChain_inl, typeD_coeff_unstableChain_vertChain,
      typeD_coeff_unstableChain_horizChain, typeD_coeff_unstableChain_unstableChain, hP,
      Units.val_one, Matrix.one_apply, ne_eq, ite_smul, one_smul, zero_smul, ite_eq_right_iff,
      and_imp, not_imp, not_true_eq_false] at hy
  · -- `κ_{k+1} → ρ₂₃ ⊗ κ_k`
    obtain ⟨rfl, hk, -⟩ := hy
    have := k.isLt
    simp only [height]
    omega
  · -- `λ_{ℓ-1} → ρ₂ ⊗ η t`
    obtain ⟨hk, rfl, -⟩ := hy
    have := Finset.le_sup (f := C.horizLength) (Finset.mem_univ h)
    simp only [height, C.horizTarget_notMem_range h, C.horizTarget_ne_horizUnpaired h,
      ↓reduceIte]
    omega
  · -- `λ_k → ρ₂₃ ⊗ λ_{k+1}`
    obtain ⟨rfl, hk, -⟩ := hy
    simp only [height]
    omega
  · -- `μ_{m-1} → ρ₂ ⊗ η₀`
    obtain ⟨hn, hj, rfl, -⟩ := hy
    simp only [height, C.horizUnpaired_notMem_range, hn, ↓reduceIte]
    omega
  · -- `μ_{j+1} → ρ₂₃ ⊗ μ_j` or `μ_j → ρ₂₃ ⊗ μ_{j+1}`
    obtain ⟨⟨hn, hj⟩ | ⟨hn, hj⟩, -⟩ := hy
    · have := j.isLt
      simp only [height, show ¬2 * C.tau < n by omega, ↓reduceIte]
      omega
    · simp only [height, hn, ↓reduceIte]
      omega

/-- **The type `D` structure is bounded** when the vertically and horizontally simplified bases
coincide, unless the framing is at least `2τ` and the distinguished elements `ξ₀` and `η₀` agree.
Its coefficients then increase a height function. -/
theorem isBounded_typeD (hP : C.basisChange = 1)
    (h : n < 2 * C.tau ∨ C.vertUnpaired ≠ C.horizUnpaired) : (C.typeD n).IsBounded :=
  (C.typeD n).isBounded_of_lt (height C n) fun x _ hxy ↦ by
    rcases x with a | x
    · exact height_inl_lt C n hP h hxy
    · exact height_inr_lt C n hP rfl hxy

/-! ### The unknot -/

variable (R) in
/-- **The unknot**: the arrow data of its knot Floer complex, with a single generator, which is both
`ξ₀` and `η₀`, no arrows, and `τ = 0`, the invariant `τ` of the unknot. -/
def unknot : SimplifiedKnotComplex R Unit Empty Empty where
  basisChange := 1
  vertSource := Empty.elim
  vertTarget := Empty.elim
  vertLength := Empty.elim
  horizSource := Empty.elim
  horizTarget := Empty.elim
  horizLength := Empty.elim
  vertUnpaired := ()
  horizUnpaired := ()
  tau := 0
  horizTarget_ne_horizSource h := h.elim
  horizSource_ne_horizUnpaired h := h.elim
  horizTarget_ne_horizUnpaired h := h.elim

@[simp]
theorem unknot_basisChange : (unknot R).basisChange = 1 :=
  (rfl)

@[simp]
theorem unknot_tau : (unknot R).tau = 0 :=
  (rfl)

/-- **The unknot complement with framing `-(n + 1)`** is the chain `torusChainTypeD n`. -/
theorem exists_reindex_typeD_unknot_neg_eq_torusChainTypeD (n : ℕ) :
    ∃ e : (unknot R).Gen (-(n + 1)) ≃ Option (Fin (n + 1)),
      ((unknot R).typeD (-(n + 1))).reindex e = torusChainTypeD R n := by
  have hK : n + 1 = (-((n : ℤ) + 1) - 2 * (unknot R).tau).natAbs := by simp; omega
  let f : Option (Fin (n + 1)) ≃ (unknot R).Gen (-(n + 1)) :=
    { toFun
        | none => .inl ()
        | some l => .inr (.inr (.inr (Fin.cast hK l)))
      invFun
        | .inl _ => none
        | .inr (.inl ⟨v, _⟩) => v.elim
        | .inr (.inr (.inl ⟨h, _⟩)) => h.elim
        | .inr (.inr (.inr j)) => some (Fin.cast hK.symm j)
      left_inv x := by cases x <;> rfl
      right_inv x := by
        rcases x with _ | ⟨v, _⟩ | ⟨h, _⟩ | j
        · rfl
        · exact v.elim
        · exact h.elim
        · rfl }
  have hK' : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
  refine ⟨f.symm, TypeDStructure.ext (funext fun x ↦ ?_) (Matrix.ext fun x y ↦ ?_)⟩
  · cases x <;> simp [f]
  · rcases x with _ | l <;> rcases y with _ | l' <;>
      simp only [TypeDStructure.reindex_coeff, Equiv.symm_symm, f, Equiv.coe_fn_mk,
        typeD_coeff_inl_inl, typeD_coeff_inl_unstableChain, typeD_coeff_unstableChain_inl,
        typeD_coeff_unstableChain_unstableChain, unknot_tau, unknot_basisChange, mul_zero,
        sub_zero, hK', Units.val_one, inv_one, Matrix.one_apply_eq, one_smul, Fin.val_cast,
        and_true, true_and, torusChainTypeD_coeff_none_right, torusChainTypeD_coeff_none_some,
        torusChainTypeD_coeff_some_some, Fin.ext_iff, Fin.val_last, Fin.val_zero] <;>
      split_ifs <;> first | omega | simp

/-- **The unknot complement with framing `0`** is the type `D` structure `δ¹ x = ρ₁₂ ⊗ x`. -/
theorem exists_reindex_typeD_unknot_zero_eq_torusRho₁₂TypeD :
    ∃ e : (unknot R).Gen 0 ≃ Unit, ((unknot R).typeD 0).reindex e = torusRho₁₂TypeD R := by
  let f : Unit ≃ (unknot R).Gen 0 :=
    { toFun _ := .inl ()
      invFun _ := ()
      left_inv _ := rfl
      right_inv x := by
        rcases x with _ | ⟨v, _⟩ | ⟨h, _⟩ | j
        · rfl
        · exact v.elim
        · exact h.elim
        · exact absurd j.isLt (by simp) }
  refine ⟨f.symm, TypeDStructure.ext (funext fun x ↦ ?_) (Matrix.ext fun x y ↦ ?_)⟩
  · simp [f]
  · simp [f]

variable (R) in
/-- The cycle of generators of the unknot complement with framing `n + 1`: the `i`-th generator is
`x` when `i ≡ 0` and `μ_{r - 1}` when `i ≡ r ≠ 0` modulo `n + 2`. -/
private def unknotCycle (n i : ℕ) : (unknot R).Gen (n + 1) :=
  if i % (n + 2) = 0 then .inl ()
  else .inr (.inr (.inr ⟨i % (n + 2) - 1, by
    have := Nat.mod_lt i (show 0 < n + 2 by omega)
    simp only [unknot_tau]
    omega⟩))

variable (R) in
/-- The cycle passes from `x` to `μ₀`, from `μ_{r - 1}` to `μ_r` and from `μₙ` back to `x`. -/
private theorem unknotCycle_cases (n i : ℕ) :
    (unknotCycle R n i = .inl () ∧
      unknotCycle R n (i + 1) = .inr (.inr (.inr ⟨0, by simp only [unknot_tau]; omega⟩))) ∨
    (∃ r, ∃ h₁ : 0 < r, ∃ h₂ : r < n + 1,
      unknotCycle R n i = .inr (.inr (.inr ⟨r - 1, by simp only [unknot_tau]; omega⟩)) ∧
      unknotCycle R n (i + 1) = .inr (.inr (.inr ⟨r, by simp only [unknot_tau]; omega⟩))) ∨
    (unknotCycle R n i = .inr (.inr (.inr ⟨n, by simp only [unknot_tau]; omega⟩)) ∧
      unknotCycle R n (i + 1) = .inl ()) := by
  have hm := Nat.mod_lt i (show 0 < n + 2 by omega)
  -- The residue of `i + 1` is the successor of that of `i`, or `0` after `n + 1`.
  have hsucc : (i + 1) % (n + 2) = if i % (n + 2) = n + 1 then 0 else i % (n + 2) + 1 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < n + 2 by omega)]
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  generalize hr : i % (n + 2) = r at hm hsucc
  rcases (show r = 0 ∨ 0 < r ∧ r < n + 1 ∨ r = n + 1 by omega) with rfl | ⟨h₁, h₂⟩ | rfl
  · refine .inl ⟨by simp [unknotCycle, hr], ?_⟩
    simp only [unknotCycle, hsucc]
    split_ifs <;> first | omega | rfl
  · refine .inr (.inl ⟨r, h₁, h₂, by simp [unknotCycle, hr, h₁.ne'], ?_⟩)
    simp only [unknotCycle, hsucc]
    split_ifs <;> first | omega | simp
  · exact .inr (.inr ⟨by simp [unknotCycle, hr], by simp [unknotCycle, hsucc]⟩)

/-- The only coefficient out of a generator of the cycle is to the next one. -/
private theorem coeff_unknotCycle_eq_zero (n i : ℕ) {y : (unknot R).Gen (n + 1)}
    (hy : y ≠ unknotCycle R n (i + 1)) :
    ((unknot R).typeD (n + 1)).coeff (unknotCycle R n i) y = 0 := by
  rcases unknotCycle_cases R n i with ⟨hi, hi'⟩ | ⟨r, h₁, h₂, hi, hi'⟩ | ⟨hi, hi'⟩ <;>
    rw [hi] <;> rw [hi'] at hy <;> rcases y with _ | ⟨⟨⟩, _⟩ | ⟨⟨⟩, _⟩ | j
  · simp [show (n : ℤ) + 1 ≠ 0 by omega]
  · simp only [ne_eq, Sum.inr.injEq, Fin.ext_iff] at hy
    simp [hy, show ¬(n : ℤ) + 1 < 0 by omega]
  · simp only [typeD_coeff_unstableChain_inl, unknot_tau, mul_zero, sub_zero]
    split_ifs <;> first | omega | rfl
  · simp only [ne_eq, Sum.inr.injEq, Fin.ext_iff] at hy
    simp only [typeD_coeff_unstableChain_unstableChain, unknot_tau, mul_zero]
    split_ifs <;> first | omega | rfl
  · exact absurd rfl hy
  · have := j.isLt
    simp only [unknot_tau, mul_zero, sub_zero] at this
    simp only [typeD_coeff_unstableChain_unstableChain, unknot_tau, mul_zero]
    split_ifs <;> first | omega | rfl

/-- The coefficient from a generator of the cycle to the next one is a chord: `ρ₁₂₃`, `ρ₂₃` or
`ρ₂`. -/
private theorem exists_coeff_unknotCycle_eq_oneStrandChord (n i : ℕ) :
    ∃ u v : Fin 4, ∃ huv : u < v,
      ((unknot R).typeD (n + 1)).coeff (unknotCycle R n i) (unknotCycle R n (i + 1)) =
        oneStrandChord R genusOne.pair huv := by
  rcases unknotCycle_cases R n i with ⟨hi, hi'⟩ | ⟨r, h₁, h₂, hi, hi'⟩ | ⟨hi, hi'⟩ <;>
    rw [hi, hi']
  · exact ⟨0, 3, by decide, by
      simp [show ¬(n : ℤ) + 1 < 0 by omega, show (0 : ℤ) < n + 1 by omega]⟩
  · refine ⟨1, 3, by decide, ?_⟩
    simp only [typeD_coeff_unstableChain_unstableChain, unknot_tau, mul_zero]
    split_ifs <;> first | omega | rfl
  · refine ⟨1, 2, by decide, ?_⟩
    simp only [typeD_coeff_unstableChain_inl, unknot_tau, unknot_basisChange, mul_zero,
      sub_zero, Units.val_one, Matrix.one_apply_eq, one_smul]
    split_ifs <;> first | omega | rfl

/-- **The unknot complement with positive framing `n + 1` is not bounded**: its generators form
the cycle `x → ρ₁₂₃ ⊗ μ₀ → ρ₂₃ ⊗ μ₁ → ⋯ → ρ₂₃ ⊗ μₙ → ρ₂ ⊗ x`, along which the iterates of `δ¹`
never vanish. So `TauCeti.SimplifiedKnotComplex.isBounded_typeD` needs its hypothesis that the
framing is below `2τ` when `ξ₀ = η₀`. -/
theorem not_isBounded_typeD_unknot [Nontrivial R] (n : ℕ) :
    ¬((unknot R).typeD (n + 1)).IsBounded :=
  TypeDStructure.not_isBounded_of_forall_coeff_eq_zero_of_tprod_ne_zero _ (unknotCycle R n)
    (fun i _ ↦ coeff_unknotCycle_eq_zero n i) fun _ ↦
      tprod_ne_zero_of_forall_eq_oneStrandChord _ _ fun t ↦ by
        simpa using exists_coeff_unknotCycle_eq_oneStrandChord n t

end SimplifiedKnotComplex

end TauCeti
