/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Dynamic
public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.MaximalAbelian
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Orthogonal.Normalizer
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.Hermitian.Commutator
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Geometry.Lie.Subgroup.Immersed.Units
import TauCeti.Geometry.Lie.Subgroup.ProductNeighborhood
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary

/-!
# The minimal parabolic subgroup of a self-adjoint linear group

Let `G` be a subgroup of `GL m ℝ`, let `𝔞` be a maximal abelian subspace of the symmetric
part of its Lie algebra `𝔤` (`Subgroup.IsMaximalAbelianSymmetric`), and let `H₀ ∈ 𝔞`. Put

* `K = G ⊓ unitarySubgroup (GL m ℝ)`, the orthogonal elements of `G`;
* `M = G.orthogonalCentralizer 𝔞`, the elements of `K` commuting with `𝔞`;
* `N = G.dynamicUnipotent H₀`, the `u ∈ G` with `exp (-t H₀) * u * exp (t H₀) → 1` as `t → ∞`.

This file defines `P = M * exp 𝔞 * N` (`Subgroup.minimalParabolic`) and proves its Langlands
decomposition: `(k, H, u) ↦ k * exp H * u` is a homeomorphism from `M × 𝔞 × N` onto `P`. The group
`P` is closed when `G` is, meets its image under `θ g = (g⁻¹)ᵀ` in `M * exp 𝔞`, and meets `K` in
`M`. When `G` is closed and stable under transposition, with finitely many components, and `H₀`
is regular (`Subgroup.IsRegularElement`), `G = K * P`. No connectedness of `G` is assumed.

`P` lies in the dynamic parabolic subgroup `Q` of `H₀`. The two agree for `GL m ℝ`, but for a
disconnected `G` the inclusion can be strict: `Q` contains the elements of `K` normalizing `𝔞` and
fixing `H₀`, and not all of these need commute with `𝔞`. This is why `P` is defined by the product
`M * exp 𝔞 * N`.

The proofs reduce to the Levi decomposition of `Q` and the polar decomposition of `GL m ℝ`. The
Levi factor of an element of `Q` is its block-diagonal part in an eigenbasis of `H₀`, so it depends
continuously on the element; for elements of `P` it is `k * exp H`, whose polar coordinates are
`k` and `H`. For `G = K * P`, the eigenspaces of `ad H₀` give `𝔤 = 𝔨 + Lie P`, so `K * P` contains
the identity component of `G` (`Subgroup.exists_mul_eq_of_mem_ambientConnectedComponentOfOne`), and
`G` is `K` times its identity component by the polar decomposition.

## Main definitions

* `Subgroup.minimalParabolic`: the subgroup `P = M * exp 𝔞 * N`.
* `Subgroup.IsMaximalAbelianSymmetric.minimalParabolicHomeomorph`: the Langlands decomposition
  `M × 𝔞 × N ≃ₜ P`.

## Main results

All in the namespace `Subgroup.IsMaximalAbelianSymmetric`:

* `mem_minimalParabolic`, `existsUnique_mul_expUnit_mul`: the elements of `P` are the products
  `k * exp H * u`, with unique factors.
* `isClosed_minimalParabolic`: `P` is closed.
* `mem_minimalParabolic_inf_map_inverseTranspose`: `P ∩ θ P = M * exp 𝔞`.
* `unitarySubgroup_inf_minimalParabolic`: `K ∩ P = M`.
* `linearLieSubalgebra_le_sup_minimalParabolic`, `exists_mul_eq`: `𝔤 = 𝔨 + Lie P` and `G = K * P`.
* `mem_minimalParabolic_of_forall_commute`: `P` contains the centre of `G`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Ch. VII §§2, 7.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup Module Filter Topology

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {m : Type*} [Fintype m] [DecidableEq m]

/-! ### The Levi factor of a dynamic parabolic subgroup depends continuously on the element -/

section LeviFactor

/-- The block-diagonal part of `B` in the basis `O`, for the level sets of `d`. -/
private def blockPart (O : GL m ℝ) (d : m → ℝ) (B : Matrix m m ℝ) : Matrix m m ℝ :=
  O * of (fun i j ↦ if d i = d j then (((O⁻¹ : GL m ℝ) : Matrix m m ℝ) * B * O) i j else 0) *
    ((O⁻¹ : GL m ℝ) : Matrix m m ℝ)

private theorem continuous_blockPart (O : GL m ℝ) (d : m → ℝ) : Continuous (blockPart O d) := by
  refine (continuous_const.matrix_mul (continuous_matrix fun i j ↦ ?_)).matrix_mul continuous_const
  simp only [of_apply]
  split_ifs
  · exact ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_elem i j
  · exact continuous_const

variable {G : Subgroup (GL m ℝ)} {X : Matrix m m ℝ}

private theorem blockPart_mul {O : GL m ℝ} {d : m → ℝ} {l u : GL m ℝ}
    (hl : l ∈ G.dynamicLevi (O * diagonal d * ((O⁻¹ : GL m ℝ) : Matrix m m ℝ)))
    (hu : u ∈ G.dynamicUnipotent (O * diagonal d * ((O⁻¹ : GL m ℝ) : Matrix m m ℝ))) :
    blockPart O d ((l * u : GL m ℝ) : Matrix m m ℝ) = l := by
  set Oi := ((O⁻¹ : GL m ℝ) : Matrix m m ℝ)
  have hl' := (mem_dynamicLevi_units_conj_diagonal_iff.1 hl).2
  have hu' := (mem_dynamicUnipotent_units_conj_diagonal_iff.1 hu).2
  have hlu : Oi * ((l * u : GL m ℝ) : Matrix m m ℝ) * O = (Oi * l * O) * (Oi * u * O) := by
    simp only [Oi, Units.val_mul, Matrix.mul_assoc, Units.mul_inv_cancel_left]
  have hblock : of (fun i j ↦ if d i = d j then
      (Oi * ((l * u : GL m ℝ) : Matrix m m ℝ) * O) i j else 0) = Oi * l * O := by
    ext i j
    rw [of_apply]
    split_ifs with hij
    · rw [hlu, Matrix.mul_apply, Finset.sum_eq_single j]
      · rw [hu' j j le_rfl, one_apply_eq, mul_one]
      · intro k _ hkj
        by_cases hik : d i = d k
        · rw [hu' k j (hik ▸ hij).le, one_apply_ne hkj, mul_zero]
        · rw [hl' i k hik, zero_mul]
      · simp
    · exact (hl' i j hij).symm
  rw [blockPart, hblock]
  simp only [Oi, Matrix.mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, Matrix.mul_one]

/-- **The Levi factor is continuous.** For symmetric `X`, the factor `l` of the Levi decomposition
`g = l * u` of an element `g` of the dynamic parabolic subgroup of `GL m ℝ`
(`Subgroup.existsUnique_dynamicLevi_mul_dynamicUnipotent`) is a continuous function of `g`. -/
private theorem exists_continuous_dynamicLevi_factor (hX : X.IsSymm) :
    ∃ L : (⊤ : Subgroup (GL m ℝ)).dynamicParabolic X → GL m ℝ, Continuous L ∧
      ∀ q, L q ∈ (⊤ : Subgroup (GL m ℝ)).dynamicLevi X ∧
        (L q)⁻¹ * q ∈ (⊤ : Subgroup (GL m ℝ)).dynamicUnipotent X := by
  have h (q : (⊤ : Subgroup (GL m ℝ)).dynamicParabolic X) :=
    (existsUnique_dynamicLevi_mul_dynamicUnipotent isClosed_univ hX
      (fun t g _ ↦ ⟨TauCeti.expUnit ((-t) • X) * g * TauCeti.expUnit (t • X), mem_top _, by
        simp only [Units.val_mul, TauCeti.expUnit_coe]⟩) q.property).exists
  choose p hl hu hp using h
  refine ⟨fun q ↦ (p q).1, ?_, fun q ↦ ⟨hl q, by
    rw [show (p q).1⁻¹ * (q : GL m ℝ) = (p q).2 by rw [← hp q, inv_mul_cancel_left]]
    exact hu q⟩⟩
  obtain ⟨O, d, -, rfl⟩ := hX.exists_orthogonal_diagonal
  rw [Units.isOpenEmbedding_val.isEmbedding.continuous_iff]
  refine ((continuous_blockPart O d).comp
    (Units.continuous_val.comp continuous_subtypeVal)).congr fun q ↦ ?_
  simp only [Function.comp_apply]
  rw [← hp q, blockPart_mul (hl q) (hu q)]

private theorem dynamicLevi_le_top (G : Subgroup (GL m ℝ)) (X : Matrix m m ℝ) :
    G.dynamicLevi X ≤ (⊤ : Subgroup (GL m ℝ)).dynamicLevi X := fun _ h ↦
  mem_dynamicLevi.2 ⟨mem_top _, (mem_dynamicLevi.1 h).2⟩

private theorem dynamicUnipotent_le_top (G : Subgroup (GL m ℝ)) (X : Matrix m m ℝ) :
    G.dynamicUnipotent X ≤ (⊤ : Subgroup (GL m ℝ)).dynamicUnipotent X := fun _ h ↦
  mem_dynamicUnipotent.2 ⟨mem_top _, (mem_dynamicUnipotent.1 h).2⟩

private theorem dynamicParabolic_le_top (G : Subgroup (GL m ℝ)) (X : Matrix m m ℝ) :
    G.dynamicParabolic X ≤ (⊤ : Subgroup (GL m ℝ)).dynamicParabolic X := fun _ h ↦
  mem_dynamicParabolic.2 ⟨mem_top _, (mem_dynamicParabolic.1 h).2⟩

/-- The Levi factor of `l * u` is `l`. -/
private theorem eq_of_inv_mul_mul_mem_dynamicUnipotent {l l' u : GL m ℝ}
    (hl : l ∈ G.dynamicLevi X) (hl' : l' ∈ (⊤ : Subgroup (GL m ℝ)).dynamicLevi X)
    (hu : u ∈ G.dynamicUnipotent X)
    (h : l'⁻¹ * (l * u) ∈ (⊤ : Subgroup (GL m ℝ)).dynamicUnipotent X) : l' = l := by
  have h1 : l'⁻¹ * l ∈
      (⊤ : Subgroup (GL m ℝ)).dynamicLevi X ⊓ (⊤ : Subgroup (GL m ℝ)).dynamicUnipotent X := by
    refine mem_inf.2 ⟨mul_mem (inv_mem hl') (dynamicLevi_le_top G X hl), ?_⟩
    have := mul_mem h (inv_mem (dynamicUnipotent_le_top G X hu))
    rwa [← mul_assoc, mul_inv_cancel_right] at this
  rwa [dynamicLevi_inf_dynamicUnipotent, mem_bot, inv_mul_eq_one] at h1

end LeviFactor

/-! ### The minimal parabolic subgroup -/

/-- The **minimal parabolic subgroup** `P = M * exp 𝔞 * N` attached to a maximal abelian subspace
`𝔞` of the symmetric part of the Lie algebra of `G` and to `H₀ ∈ 𝔞`, where
`M = G.orthogonalCentralizer 𝔞` and `N = G.dynamicUnipotent H₀`. It is defined for all arguments
as the subgroup generated by `M`, `exp 𝔞` and `N`; `Subgroup.mem_minimalParabolic` shows that it
is the set of products `k * exp H * u`. -/
def minimalParabolic (G : Subgroup (GL m ℝ)) (𝔞 : Submodule ℝ (Matrix m m ℝ))
    (H₀ : Matrix m m ℝ) : Subgroup (GL m ℝ) :=
  G.orthogonalCentralizer 𝔞 ⊔ closure (TauCeti.expUnit '' (𝔞 : Set (Matrix m m ℝ))) ⊔
    G.dynamicUnipotent H₀

variable {G : Subgroup (GL m ℝ)} {𝔞 : Submodule ℝ (Matrix m m ℝ)} {H₀ : Matrix m m ℝ}

/-- The minimal parabolic subgroup is generated by `M`, `exp 𝔞` and `N`. -/
theorem minimalParabolic_def (G : Subgroup (GL m ℝ)) (𝔞 : Submodule ℝ (Matrix m m ℝ))
    (H₀ : Matrix m m ℝ) :
    G.minimalParabolic 𝔞 H₀ = G.orthogonalCentralizer 𝔞 ⊔
      closure (TauCeti.expUnit '' (𝔞 : Set (Matrix m m ℝ))) ⊔ G.dynamicUnipotent H₀ :=
  (rfl)

/-- `M` lies in `P`. -/
theorem orthogonalCentralizer_le_minimalParabolic (G : Subgroup (GL m ℝ))
    (𝔞 : Submodule ℝ (Matrix m m ℝ)) (H₀ : Matrix m m ℝ) :
    G.orthogonalCentralizer 𝔞 ≤ G.minimalParabolic 𝔞 H₀ :=
  le_sup_left.trans le_sup_left

/-- `N` lies in `P`. -/
theorem dynamicUnipotent_le_minimalParabolic (G : Subgroup (GL m ℝ))
    (𝔞 : Submodule ℝ (Matrix m m ℝ)) (H₀ : Matrix m m ℝ) :
    G.dynamicUnipotent H₀ ≤ G.minimalParabolic 𝔞 H₀ :=
  le_sup_right

/-- `exp 𝔞` lies in `P`. -/
theorem expUnit_mem_minimalParabolic {H : Matrix m m ℝ} (hH : H ∈ 𝔞) :
    TauCeti.expUnit H ∈ G.minimalParabolic 𝔞 H₀ :=
  (le_sup_right.trans le_sup_left : _ ≤ G.minimalParabolic 𝔞 H₀)
    (subset_closure (Set.mem_image_of_mem _ hH))

namespace IsMaximalAbelianSymmetric

variable (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞)
include h𝔞

theorem isHermitian {H : Matrix m m ℝ} (hH : H ∈ 𝔞) : H.IsHermitian :=
  (conjTranspose_eq_transpose_of_trivial H).trans (h𝔞.isSymm H hH)

theorem expUnit_mem {H : Matrix m m ℝ} (hH : H ∈ 𝔞) : TauCeti.expUnit H ∈ G := by
  simpa using mem_linearLieAlgebra_iff.1 (h𝔞.mem_linearLieAlgebra H hH) 1

/-- `M * exp 𝔞` commutes with `𝔞`. -/
private theorem commute_mul_expUnit {k : GL m ℝ} (hk : k ∈ G.orthogonalCentralizer 𝔞)
    {H H' : Matrix m m ℝ} (hH : H ∈ 𝔞) (hH' : H' ∈ 𝔞) :
    Commute ((k * TauCeti.expUnit H : GL m ℝ) : Matrix m m ℝ) H' := by
  rw [Units.val_mul, TauCeti.expUnit_coe]
  exact ((mem_orthogonalCentralizer.1 hk).2.2 H' hH').mul_left (h𝔞.commute H hH H' hH').exp_left

omit h𝔞 in
private theorem commute_expUnit {k : GL m ℝ} (hk : k ∈ G.orthogonalCentralizer 𝔞)
    {H : Matrix m m ℝ} (hH : H ∈ 𝔞) : Commute k (TauCeti.expUnit H) :=
  Units.ext (by
    simpa only [Units.val_mul, TauCeti.expUnit_coe] using
      ((mem_orthogonalCentralizer.1 hk).2.2 H hH).exp_right.eq)

/-- `M * exp 𝔞` lies in the dynamic Levi subgroup of each element of `𝔞`. -/
theorem mul_expUnit_mem_dynamicLevi (hH₀ : H₀ ∈ 𝔞) {k : GL m ℝ}
    (hk : k ∈ G.orthogonalCentralizer 𝔞) {H : Matrix m m ℝ} (hH : H ∈ 𝔞) :
    k * TauCeti.expUnit H ∈ G.dynamicLevi H₀ :=
  mem_dynamicLevi.2 ⟨G.mul_mem (mem_orthogonalCentralizer.1 hk).1 (h𝔞.expUnit_mem hH),
    h𝔞.commute_mul_expUnit hk hH hH₀⟩

/-- **`P = M * exp 𝔞 * N`**: the elements of the minimal parabolic subgroup are the products
`k * exp H * u` with `k ∈ M`, `H ∈ 𝔞` and `u ∈ N`. -/
theorem mem_minimalParabolic (hH₀ : H₀ ∈ 𝔞) {g : GL m ℝ} :
    g ∈ G.minimalParabolic 𝔞 H₀ ↔ ∃ k ∈ G.orthogonalCentralizer 𝔞, ∃ H ∈ 𝔞,
      ∃ u ∈ G.dynamicUnipotent H₀, k * TauCeti.expUnit H * u = g := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · have hLQ {k H} (hk : k ∈ G.orthogonalCentralizer 𝔞) (hH : H ∈ 𝔞) :
        k * TauCeti.expUnit H ∈ G.dynamicParabolic H₀ :=
      dynamicLevi_le_dynamicParabolic G H₀ (h𝔞.mul_expUnit_mem_dynamicLevi hH₀ hk hH)
    let S : Subgroup (GL m ℝ) :=
      { carrier := {g | ∃ k ∈ G.orthogonalCentralizer 𝔞, ∃ H ∈ 𝔞,
          ∃ u ∈ G.dynamicUnipotent H₀, k * TauCeti.expUnit H * u = g}
        one_mem' := ⟨1, one_mem _, 0, zero_mem _, 1, one_mem _, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨k, hk, H, hH, u, hu, rfl⟩ ⟨k', hk', H', hH', u', hu', rfl⟩
          have hn := mul_mul_inv_mem_dynamicUnipotent
            (inv_mem (hLQ hk' hH')) hu
          refine ⟨k * k', mul_mem hk hk', H + H', add_mem hH hH', _, mul_mem hn hu', ?_⟩
          rw [TauCeti.expUnit_add_of_commute (h𝔞.commute H hH H' hH')]
          have hc := (commute_expUnit hk' hH).eq
          calc k * k' * (TauCeti.expUnit H * TauCeti.expUnit H') * _
              = k * (k' * TauCeti.expUnit H) * TauCeti.expUnit H' *
                ((k' * TauCeti.expUnit H')⁻¹ * u * (k' * TauCeti.expUnit H')⁻¹⁻¹ * u') := by
                simp only [mul_assoc]
            _ = _ := by rw [hc]; group
        inv_mem' := by
          rintro _ ⟨k, hk, H, hH, u, hu, rfl⟩
          refine ⟨k⁻¹, inv_mem hk, -H, neg_mem hH, _,
            mul_mul_inv_mem_dynamicUnipotent (hLQ hk hH) (inv_mem hu), ?_⟩
          rw [TauCeti.expUnit_neg]
          have hc := (commute_expUnit hk hH).inv_inv.eq
          rw [hc]
          group }
    refine (sup_le (sup_le (fun k hk ↦ ?_) ((closure_le _).2 ?_)) fun u hu ↦ ?_ :
      G.minimalParabolic 𝔞 H₀ ≤ S) hg
    · exact ⟨k, hk, 0, zero_mem _, 1, one_mem _, by simp⟩
    · rintro _ ⟨H, hH, rfl⟩
      exact ⟨1, one_mem _, H, hH, 1, one_mem _, by simp⟩
    · exact ⟨1, one_mem _, 0, zero_mem _, u, hu, by simp⟩
  · rintro ⟨k, hk, H, hH, u, hu, rfl⟩
    exact mul_mem (mul_mem (orthogonalCentralizer_le_minimalParabolic G 𝔞 H₀ hk)
      (expUnit_mem_minimalParabolic hH)) (dynamicUnipotent_le_minimalParabolic G 𝔞 H₀ hu)

/-- `P` lies in the dynamic parabolic subgroup of `H₀`. The inclusion can be strict when `G` is
disconnected. -/
theorem minimalParabolic_le_dynamicParabolic (hH₀ : H₀ ∈ 𝔞) :
    G.minimalParabolic 𝔞 H₀ ≤ G.dynamicParabolic H₀ := by
  intro g hg
  obtain ⟨k, hk, H, hH, u, hu, rfl⟩ := (h𝔞.mem_minimalParabolic hH₀).1 hg
  exact mul_mem (dynamicLevi_le_dynamicParabolic G H₀ (h𝔞.mul_expUnit_mem_dynamicLevi hH₀ hk hH))
    (dynamicUnipotent_le_dynamicParabolic G H₀ hu)

/-- `P` lies in `G`. -/
theorem minimalParabolic_le (hH₀ : H₀ ∈ 𝔞) : G.minimalParabolic 𝔞 H₀ ≤ G :=
  (h𝔞.minimalParabolic_le_dynamicParabolic hH₀).trans (dynamicParabolic_le G H₀)

/-! ### Uniqueness and topology of the Langlands decomposition -/

private theorem isSelfAdjoint {H : Matrix m m ℝ} (hH : H ∈ 𝔞) : IsSelfAdjoint H :=
  Matrix.isHermitian_iff_isSelfAdjoint.1 (h𝔞.isHermitian hH)

/-- `k * exp H` in terms of the polar decomposition of `GL m ℝ`. -/
private theorem unitaryCartanHomeomorph_apply {k : GL m ℝ} (hk : k ∈ G.orthogonalCentralizer 𝔞)
    {H : Matrix m m ℝ} (hH : H ∈ 𝔞) :
    unitaryCartanHomeomorph m ℝ
      (⟨k, (mem_orthogonalCentralizer.1 hk).2.1⟩, ⟨H, h𝔞.isSelfAdjoint hH⟩) =
        k * TauCeti.expUnit H :=
  Units.ext (by rw [val_unitaryCartanHomeomorph_apply, Units.val_mul, TauCeti.expUnit_coe])

/-- The factors of `k * exp H` with `k ∈ M` and `H ∈ 𝔞` are unique, by the polar decomposition. -/
private theorem eq_and_eq_of_mul_expUnit_eq {k k' : GL m ℝ} (hk : k ∈ G.orthogonalCentralizer 𝔞)
    (hk' : k' ∈ G.orthogonalCentralizer 𝔞) {H H' : Matrix m m ℝ} (hH : H ∈ 𝔞) (hH' : H' ∈ 𝔞)
    (h : k * TauCeti.expUnit H = k' * TauCeti.expUnit H') : k = k' ∧ H = H' := by
  rw [← h𝔞.unitaryCartanHomeomorph_apply hk hH, ← h𝔞.unitaryCartanHomeomorph_apply hk' hH',
    (unitaryCartanHomeomorph m ℝ).injective.eq_iff, Prod.mk.injEq] at h
  exact ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩

/-- **Uniqueness in the Langlands decomposition `P = M * exp 𝔞 * N`**: the factors `k ∈ M`,
`H ∈ 𝔞` and `u ∈ N` of an element `k * exp H * u` of the minimal parabolic subgroup are unique. -/
theorem eq_of_mul_expUnit_mul_eq (hH₀ : H₀ ∈ 𝔞) {k k' : GL m ℝ}
    (hk : k ∈ G.orthogonalCentralizer 𝔞) (hk' : k' ∈ G.orthogonalCentralizer 𝔞)
    {H H' : Matrix m m ℝ} (hH : H ∈ 𝔞) (hH' : H' ∈ 𝔞) {u u' : GL m ℝ}
    (hu : u ∈ G.dynamicUnipotent H₀) (hu' : u' ∈ G.dynamicUnipotent H₀)
    (h : k * TauCeti.expUnit H * u = k' * TauCeti.expUnit H' * u') :
    k = k' ∧ H = H' ∧ u = u' := by
  have hl := h𝔞.mul_expUnit_mem_dynamicLevi hH₀ hk hH
  have hl' := h𝔞.mul_expUnit_mem_dynamicLevi hH₀ hk' hH'
  -- `u * u'⁻¹` lies in both the Levi and the unipotent subgroup.
  have huu : u * u'⁻¹ ∈ G.dynamicLevi H₀ ⊓ G.dynamicUnipotent H₀ := by
    refine mem_inf.2 ⟨?_, mul_mem hu (inv_mem hu')⟩
    have : u * u'⁻¹ = (k * TauCeti.expUnit H)⁻¹ * (k' * TauCeti.expUnit H') := by
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, h, mul_inv_cancel_right]
    rw [this]
    exact mul_mem (inv_mem hl) hl'
  rw [dynamicLevi_inf_dynamicUnipotent, mem_bot, mul_inv_eq_one] at huu
  subst huu
  obtain ⟨hkk, hHH⟩ := h𝔞.eq_and_eq_of_mul_expUnit_eq hk hk' hH hH' (mul_right_cancel h)
  exact ⟨hkk, hHH, rfl⟩

/-- **The Langlands decomposition `P = M * exp 𝔞 * N`**: every element of the minimal parabolic
subgroup is `k * exp H * u` for unique `k ∈ M`, `H ∈ 𝔞` and `u ∈ N`. -/
theorem existsUnique_mul_expUnit_mul (hH₀ : H₀ ∈ 𝔞) {g : GL m ℝ}
    (hg : g ∈ G.minimalParabolic 𝔞 H₀) :
    ∃! p : G.orthogonalCentralizer 𝔞 × 𝔞 × G.dynamicUnipotent H₀,
      (p.1 : GL m ℝ) * TauCeti.expUnit (p.2.1 : Matrix m m ℝ) * p.2.2 = g := by
  obtain ⟨k, hk, H, hH, u, hu, rfl⟩ := (h𝔞.mem_minimalParabolic hH₀).1 hg
  refine ⟨(⟨k, hk⟩, ⟨H, hH⟩, ⟨u, hu⟩), rfl, fun p hp ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := h𝔞.eq_of_mul_expUnit_mul_eq hH₀ p.1.property hk p.2.1.property hH
    p.2.2.property hu hp
  exact Prod.ext (Subtype.ext h1) (Prod.ext (Subtype.ext h2) (Subtype.ext h3))

/-- `M * exp 𝔞` is closed: it is the image of `M × 𝔞` under the polar homeomorphism. -/
private theorem isClosed_setOf_mul_expUnit (hG : IsClosed (G : Set (GL m ℝ))) :
    IsClosed {g | ∃ k ∈ G.orthogonalCentralizer 𝔞, ∃ H ∈ 𝔞, k * TauCeti.expUnit H = g} := by
  have hS : IsClosed {p : unitarySubgroup (GL m ℝ) × selfAdjoint (Matrix m m ℝ) |
      (p.1 : GL m ℝ) ∈ G.orthogonalCentralizer 𝔞 ∧ (p.2 : Matrix m m ℝ) ∈ 𝔞} :=
    ((isClosed_orthogonalCentralizer hG 𝔞).preimage
      (continuous_subtypeVal.comp continuous_fst)).inter
      (𝔞.isClosed_of_finiteDimensional.preimage (continuous_subtypeVal.comp continuous_snd))
  convert (unitaryCartanHomeomorph m ℝ).isClosedMap _ hS using 1
  ext g
  constructor
  · rintro ⟨k, hk, H, hH, rfl⟩
    exact ⟨_, ⟨hk, hH⟩, h𝔞.unitaryCartanHomeomorph_apply hk hH⟩
  · rintro ⟨p, ⟨hk, hH⟩, rfl⟩
    exact ⟨_, hk, _, hH, (h𝔞.unitaryCartanHomeomorph_apply hk hH).symm⟩

/-- **The minimal parabolic subgroup of a closed `G` is closed.** -/
theorem isClosed_minimalParabolic (hG : IsClosed (G : Set (GL m ℝ))) (hH₀ : H₀ ∈ 𝔞) :
    IsClosed (G.minimalParabolic 𝔞 H₀ : Set (GL m ℝ)) := by
  obtain ⟨L, hLc, hL⟩ := exists_continuous_dynamicLevi_factor (h𝔞.isSymm H₀ hH₀)
  -- `P` consists of the `q = l * u` in the dynamic parabolic subgroup of `GL m ℝ` with
  -- `l ∈ M * exp 𝔞` and `u ∈ N`.
  have hP : (G.minimalParabolic 𝔞 H₀ : Set (GL m ℝ)) = Subtype.val ''
      (L ⁻¹' {g | ∃ k ∈ G.orthogonalCentralizer 𝔞, ∃ H ∈ 𝔞, k * TauCeti.expUnit H = g} ∩
        (fun q ↦ (L q)⁻¹ * q) ⁻¹' G.dynamicUnipotent H₀) := by
    ext g
    constructor
    · intro hg
      obtain ⟨k, hk, H, hH, u, hu, rfl⟩ := (h𝔞.mem_minimalParabolic hH₀).1 hg
      let q : (⊤ : Subgroup (GL m ℝ)).dynamicParabolic H₀ :=
        ⟨_, dynamicParabolic_le_top G H₀ (h𝔞.minimalParabolic_le_dynamicParabolic hH₀ hg)⟩
      have hLq : L q = k * TauCeti.expUnit H := eq_of_inv_mul_mul_mem_dynamicUnipotent
        (h𝔞.mul_expUnit_mem_dynamicLevi hH₀ hk hH) (hL q).1 hu (hL q).2
      refine ⟨q, ⟨⟨k, hk, H, hH, hLq.symm⟩, ?_⟩, rfl⟩
      rw [Set.mem_preimage, hLq, inv_mul_cancel_left]
      exact hu
    · rintro ⟨q, ⟨⟨k, hk, H, hH, hkH⟩, hu⟩, rfl⟩
      exact (h𝔞.mem_minimalParabolic hH₀).2 ⟨k, hk, H, hH, _, hu, by
        rw [hkH, mul_inv_cancel_left]⟩
  rw [hP]
  exact (isClosed_dynamicParabolic isClosed_univ (h𝔞.isSymm H₀ hH₀)).isClosedEmbedding_subtypeVal
    |>.isClosedMap _ (((h𝔞.isClosed_setOf_mul_expUnit hG).preimage hLc).inter
      ((isClosed_dynamicUnipotent hG (h𝔞.isSymm H₀ hH₀)).preimage
        (hLc.inv.mul continuous_subtypeVal)))

/-- The product `k * exp H * u` as an element of `P`. -/
private def langlandsMap (hH₀ : H₀ ∈ 𝔞)
    (p : G.orthogonalCentralizer 𝔞 × 𝔞 × G.dynamicUnipotent H₀) : G.minimalParabolic 𝔞 H₀ :=
  ⟨p.1 * TauCeti.expUnit (p.2.1 : Matrix m m ℝ) * p.2.2, (h𝔞.mem_minimalParabolic hH₀).2
    ⟨p.1, p.1.property, p.2.1, p.2.1.property, p.2.2, p.2.2.property, rfl⟩⟩

private theorem surjective_langlandsMap (hH₀ : H₀ ∈ 𝔞) :
    Function.Surjective (h𝔞.langlandsMap hH₀) := by
  rintro ⟨g, hg⟩
  obtain ⟨p, hp, -⟩ := h𝔞.existsUnique_mul_expUnit_mul hH₀ hg
  exact ⟨p, Subtype.ext hp⟩

/-- The multiplication map `M × 𝔞 × N → P` is an embedding: the Levi factor is continuous, and
`k` and `H` are its polar coordinates. -/
private theorem isEmbedding_langlandsMap (hH₀ : H₀ ∈ 𝔞) :
    IsEmbedding (h𝔞.langlandsMap hH₀) := by
  obtain ⟨L, hLc, hL⟩ := exists_continuous_dynamicLevi_factor (h𝔞.isSymm H₀ hH₀)
  let ι : G.minimalParabolic 𝔞 H₀ → (⊤ : Subgroup (GL m ℝ)).dynamicParabolic H₀ :=
    inclusion ((h𝔞.minimalParabolic_le_dynamicParabolic hH₀).trans (dynamicParabolic_le_top G H₀))
  have hι : Continuous ι := continuous_subtypeVal.subtype_mk _
  let e := (unitaryCartanHomeomorph m ℝ).symm
  let ψ : G.minimalParabolic 𝔞 H₀ → GL m ℝ × Matrix m m ℝ × GL m ℝ := fun q ↦
    ((e (L (ι q))).1, (e (L (ι q))).2, (L (ι q))⁻¹ * q)
  have hψ : Continuous ψ := by
    have h := e.continuous.comp (hLc.comp hι)
    exact (continuous_subtypeVal.comp (continuous_fst.comp h)).prodMk
      ((continuous_subtypeVal.comp (continuous_snd.comp h)).prodMk
        ((hLc.comp hι).inv.mul continuous_subtypeVal))
  refine IsEmbedding.of_comp (Continuous.subtype_mk ?_ _) hψ ?_
  · exact ((continuous_subtypeVal.comp continuous_fst).mul (TauCeti.continuous_expUnit.comp
      (continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)))).mul
        (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd))
  · convert IsEmbedding.subtypeVal.prodMap
      (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal) using 1
    funext p
    have hLp : L (ι (h𝔞.langlandsMap hH₀ p)) = p.1 * TauCeti.expUnit (p.2.1 : Matrix m m ℝ) :=
      eq_of_inv_mul_mul_mem_dynamicUnipotent
        (h𝔞.mul_expUnit_mem_dynamicLevi hH₀ p.1.property p.2.1.property) (hL _).1
        p.2.2.property (hL _).2
    have he := (Homeomorph.symm_apply_eq _).2
      (h𝔞.unitaryCartanHomeomorph_apply p.1.property p.2.1.property).symm
    have hp : (h𝔞.langlandsMap hH₀ p : GL m ℝ) =
      p.1 * TauCeti.expUnit (p.2.1 : Matrix m m ℝ) * p.2.2 := rfl
    simp only [Function.comp_apply, ψ, e, hLp, he, hp, inv_mul_cancel_left, Prod.map]

/-- **The Langlands decomposition of the minimal parabolic subgroup** of a subgroup `G` of
`GL m ℝ`, as a homeomorphism `M × 𝔞 × N ≃ₜ P`, `(k, H, u) ↦ k * exp H * u`. -/
def minimalParabolicHomeomorph (hH₀ : H₀ ∈ 𝔞) :
    G.orthogonalCentralizer 𝔞 × 𝔞 × G.dynamicUnipotent H₀ ≃ₜ G.minimalParabolic 𝔞 H₀ :=
  (h𝔞.isEmbedding_langlandsMap hH₀).toHomeomorphOfSurjective (h𝔞.surjective_langlandsMap hH₀)

/-- The Langlands homeomorphism sends `(k, H, u)` to `k * exp H * u`. -/
@[simp]
theorem coe_minimalParabolicHomeomorph_apply (hH₀ : H₀ ∈ 𝔞)
    (p : G.orthogonalCentralizer 𝔞 × 𝔞 × G.dynamicUnipotent H₀) :
    (h𝔞.minimalParabolicHomeomorph hH₀ p : GL m ℝ) =
      p.1 * TauCeti.expUnit (p.2.1 : Matrix m m ℝ) * p.2.2 := by
  rfl

/-! ### The intersections with `K` and with the opposite group -/

/-- **`P ∩ θ P = M * exp 𝔞`**, for the inverse transpose `θ g = (g⁻¹)ᵀ`. -/
theorem mem_minimalParabolic_inf_map_inverseTranspose (hH₀ : H₀ ∈ 𝔞) {g : GL m ℝ} :
    g ∈ G.minimalParabolic 𝔞 H₀ ⊓
        (G.minimalParabolic 𝔞 H₀).map inverseTranspose.toMonoidHom ↔
      ∃ k ∈ G.orthogonalCentralizer 𝔞, ∃ H ∈ 𝔞, k * TauCeti.expUnit H = g := by
  constructor
  · rintro ⟨hg, hgθ⟩
    obtain ⟨k, hk, H, hH, u, hu, rfl⟩ := (h𝔞.mem_minimalParabolic hH₀).1 hg
    have hl := dynamicLevi_le_top G H₀ (h𝔞.mul_expUnit_mem_dynamicLevi hH₀ hk hH)
    have hP := (h𝔞.minimalParabolic_le_dynamicParabolic hH₀).trans (dynamicParabolic_le_top G H₀)
    have h1 : k * TauCeti.expUnit H * u ∈ (⊤ : Subgroup (GL m ℝ)).dynamicLevi H₀ := by
      rw [← dynamicParabolic_inf_map_inverseTranspose (fun _ _ ↦ mem_top _) (h𝔞.isSymm H₀ hH₀)]
      exact ⟨hP hg, map_mono hP hgθ⟩
    have h2 : u ∈
        (⊤ : Subgroup (GL m ℝ)).dynamicLevi H₀ ⊓ (⊤ : Subgroup (GL m ℝ)).dynamicUnipotent H₀ :=
      mem_inf.2 ⟨(mul_mem_cancel_left hl).1 h1, dynamicUnipotent_le_top G H₀ hu⟩
    rw [dynamicLevi_inf_dynamicUnipotent, mem_bot] at h2
    exact ⟨k, hk, H, hH, by rw [h2, mul_one]⟩
  · rintro ⟨k, hk, H, hH, rfl⟩
    have hP {H} (hH : H ∈ 𝔞) : k * TauCeti.expUnit H ∈ G.minimalParabolic 𝔞 H₀ :=
      mul_mem (orthogonalCentralizer_le_minimalParabolic G 𝔞 H₀ hk)
        (expUnit_mem_minimalParabolic hH)
    refine mem_inf.2 ⟨hP hH, ?_⟩
    rw [mem_map_equiv, inverseTranspose_symm]
    convert hP (neg_mem hH) using 1
    rw [map_mul]
    congr 1
    · ext1
      rw [coe_inverseTranspose,
        TauCeti.coe_inv_eq_transpose_of_mem_unitarySubgroup (mem_orthogonalCentralizer.1 hk).2.1,
        transpose_transpose]
    · ext1
      rw [coe_inverseTranspose, ← TauCeti.expUnit_neg, TauCeti.expUnit_coe, ← exp_transpose,
        transpose_neg, h𝔞.isSymm H hH]

/-- **`K ∩ P = M`**: the orthogonal elements of the minimal parabolic subgroup are those of
`M = G.orthogonalCentralizer 𝔞`. -/
theorem unitarySubgroup_inf_minimalParabolic (hH₀ : H₀ ∈ 𝔞) :
    unitarySubgroup (GL m ℝ) ⊓ G.minimalParabolic 𝔞 H₀ = G.orthogonalCentralizer 𝔞 := by
  refine le_antisymm ?_ (le_inf (fun k hk ↦ (mem_orthogonalCentralizer.1 hk).2.1)
    (orthogonalCentralizer_le_minimalParabolic G 𝔞 H₀))
  rintro g ⟨hgK, hgP⟩
  have hθ : inverseTranspose g = g := by
    ext1
    rw [coe_inverseTranspose, TauCeti.coe_inv_eq_transpose_of_mem_unitarySubgroup hgK,
      transpose_transpose]
  obtain ⟨k, hk, H, hH, rfl⟩ := (h𝔞.mem_minimalParabolic_inf_map_inverseTranspose hH₀).1
    ⟨hgP, ⟨g, hgP, hθ⟩⟩
  have hH1 : TauCeti.expUnit H ∈ unitarySubgroup (GL m ℝ) :=
    (mul_mem_cancel_left (mem_orthogonalCentralizer.1 hk).2.1).1 hgK
  -- `exp H` is orthogonal and symmetric, so `exp H = exp (-H)` and `H = 0`.
  have h1 := TauCeti.coe_inv_eq_transpose_of_mem_unitarySubgroup hH1
  rw [← TauCeti.expUnit_neg, TauCeti.expUnit_coe, TauCeti.expUnit_coe, ← exp_transpose,
    h𝔞.isSymm H hH, (h𝔞.isHermitian hH).neg.exp_eq_exp_iff (h𝔞.isHermitian hH),
    neg_eq_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at h1
  rwa [h1, TauCeti.expUnit_zero, mul_one]

end IsMaximalAbelianSymmetric

/-! ### The decomposition `G = K * P` -/

/-- For `c > 0`, an element `Z` of the Lie algebra of `G` with `H₀ * Z - Z * H₀ = c • Z`
exponentiates into the dynamic unipotent subgroup of `H₀`: the conjugates of `exp (t • Z)` are
`exp ((t * e^{-c s}) • Z)`. -/
theorem expUnit_mem_dynamicUnipotent {Z : Matrix m m ℝ} (hZ : Z ∈ G.linearLieAlgebra) {c : ℝ}
    (hc : 0 < c) (h : H₀ * Z - Z * H₀ = c • Z) (t : ℝ) :
    TauCeti.expUnit (t • Z) ∈ G.dynamicUnipotent H₀ := by
  refine mem_dynamicUnipotent.2 ⟨mem_linearLieAlgebra_iff.1 hZ t, ?_⟩
  have hsemi : SemiconjBy Z (c • 1 + H₀) H₀ := by
    rw [SemiconjBy, mul_add, mul_smul_comm, mul_one, ← h, sub_add_cancel]
  have hconj (s : ℝ) : NormedSpace.exp ((-s) • H₀) * Z * NormedSpace.exp (s • H₀) =
      Real.exp (-s * c) • Z := by
    have h1 : SemiconjBy Z ((-s) • (c • 1 + H₀)) ((-s) • H₀) := by
      rw [SemiconjBy, mul_smul_comm, hsemi.eq, smul_mul_assoc]
    have h2 : NormedSpace.exp ((-s) • (c • (1 : Matrix m m ℝ) + H₀)) =
        Real.exp (-s * c) • NormedSpace.exp ((-s) • H₀) := by
      rw [smul_add, smul_smul, NormedSpace.exp_add_of_commute ((Commute.one_left _).smul_left _),
        ← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm,
        ← Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [← h1.exp_right.eq, h2, mul_smul_comm, smul_mul_assoc, mul_assoc, neg_smul,
      Matrix.exp_neg_mul_exp, mul_one]
  have hflow (s : ℝ) : NormedSpace.exp ((-s) • H₀) *
      ((TauCeti.expUnit (t • Z) : GL m ℝ) : Matrix m m ℝ) * NormedSpace.exp (s • H₀) =
        NormedSpace.exp ((t * Real.exp (-s * c)) • Z) := by
    have h1 := congrArg Units.val (TauCeti.expUnit_units_conj (TauCeti.expUnit ((-s) • H₀)) (t • Z))
    rw [← TauCeti.expUnit_neg, TauCeti.expUnit_coe, Units.val_mul, Units.val_mul,
      TauCeti.expUnit_coe, TauCeti.expUnit_coe, neg_smul, neg_neg] at h1
    rw [neg_smul, ← h1, ← neg_smul, mul_smul_comm, smul_mul_assoc, hconj, smul_smul]
  simp only [hflow]
  have hlim : Tendsto (fun s : ℝ ↦ (t * Real.exp (-s * c)) • Z) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ Real.exp (-s * c)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_mul_const hc)
    simpa using (h1.const_mul t).smul_const Z
  exact ((NormedSpace.exp_continuous (𝔸 := Matrix m m ℝ)).tendsto' 0 1
    NormedSpace.exp_zero).comp hlim

namespace IsMaximalAbelianSymmetric

variable (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞)
include h𝔞

omit h𝔞 in
private theorem transpose_mem_linearLieSubalgebra (hstar : ∀ g ∈ G, star g ∈ G) {Z : Matrix m m ℝ}
    (hZ : Z ∈ G.linearLieSubalgebra) : Zᵀ ∈ G.linearLieSubalgebra := by
  rw [mem_linearLieSubalgebra_iff_mem_linearLieAlgebra] at hZ ⊢
  rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
  exact star_mem_linearLieAlgebra hstar hZ

/-- For `H₀` regular, the symmetric part of an element of the Lie algebra of `G` commuting with `H₀`
lies in `𝔞`. -/
private theorem smul_add_transpose_mem (hstar : ∀ g ∈ G, star g ∈ G)
    (hH₀ : G.IsRegularElement 𝔞 H₀) {Z : Matrix m m ℝ} (hZ : Z ∈ G.linearLieSubalgebra)
    (hc : Commute Z H₀) : (2⁻¹ : ℝ) • (Z + Zᵀ) ∈ 𝔞 := by
  have hZ' := (mem_linearLieSubalgebra_iff_mem_linearLieAlgebra G).1 hZ
  have hcomm := hH₀.commute_of_commute Z hZ' hc
  have hcommT (H) (hH : H ∈ 𝔞) : Commute Zᵀ H := by
    have h1 := congrArg transpose (hcomm H hH).eq
    rw [transpose_mul, transpose_mul, h𝔞.isSymm H hH] at h1
    exact h1.symm
  refine h𝔞.mem_of_forall_commute _ ((mem_linearLieSubalgebra_iff_mem_linearLieAlgebra _).1
    (SMulMemClass.smul_mem _ (add_mem hZ (transpose_mem_linearLieSubalgebra hstar hZ)))) ?_
    fun H hH ↦ ((hcomm H hH).add_left (hcommT H hH)).smul_left _
  rw [IsSymm, transpose_smul, transpose_add, transpose_transpose, add_comm]

/-- **The Lie algebra of `G` is the sum of those of `K = G ∩ O(m)` and of `P`**, for `G`
transpose-stable and `H₀` regular. In an eigenbasis of `ad H₀` on `𝔤`, the eigenvectors with
positive eigenvalue lie in the Lie algebra of `N`; one with negative eigenvalue is
`Z = (Z - Zᵀ) + Zᵀ`; and by regularity the centralizer of `H₀` commutes with `𝔞`, so that its
symmetric elements lie in `𝔞`. -/
theorem linearLieSubalgebra_le_sup_minimalParabolic (hstar : ∀ g ∈ G, star g ∈ G)
    (hH₀ : G.IsRegularElement 𝔞 H₀) :
    G.linearLieSubalgebra.toSubmodule ≤
      (G ⊓ unitarySubgroup (GL m ℝ)).linearLieSubalgebra.toSubmodule ⊔
        (G.minimalParabolic 𝔞 H₀).linearLieSubalgebra.toSubmodule := by
  set V := G.linearLieSubalgebra.toSubmodule
  set E := (G ⊓ unitarySubgroup (GL m ℝ)).linearLieSubalgebra.toSubmodule
  set F := (G.minimalParabolic 𝔞 H₀).linearLieSubalgebra.toSubmodule
  have hVT (Z) (hZ : Z ∈ V) : Zᵀ ∈ V := transpose_mem_linearLieSubalgebra hstar hZ
  have hskew (Z) (hZ : Z ∈ V) (h : Zᵀ = -Z) : Z ∈ E := by
    refine (mem_linearLieSubalgebra_iff_forall_expUnit _).2 fun t ↦
      mem_inf.2 ⟨(mem_linearLieSubalgebra_iff_forall_expUnit G).1 hZ t, ?_⟩
    rw [TauCeti.mem_unitarySubgroup_GL_iff, TauCeti.expUnit_coe, ← exp_transpose, transpose_smul, h,
      smul_neg, Matrix.exp_mul_exp_neg]
  have h𝔞F : 𝔞 ≤ F := fun H hH ↦
    (mem_linearLieSubalgebra_iff_forall_expUnit _).2 fun t ↦
      expUnit_mem_minimalParabolic (𝔞.smul_mem t hH)
  have hpos (Z) (hZ : Z ∈ V) (c : ℝ) (hc : 0 < c) (h : H₀ * Z - Z * H₀ = c • Z) : Z ∈ F :=
    (mem_linearLieSubalgebra_iff_forall_expUnit _).2 fun t ↦
      dynamicUnipotent_le_minimalParabolic G 𝔞 H₀ (expUnit_mem_dynamicUnipotent
        ((mem_linearLieSubalgebra_iff_mem_linearLieAlgebra G).1 hZ) hc h t)
  set D : End ℝ (Matrix m m ℝ) := LinearMap.mulLeft ℝ H₀ - LinearMap.mulRight ℝ H₀
  have hDV (Z) (hZ : Z ∈ V) : D Z ∈ V :=
    G.linearLieSubalgebra.lie_mem ((mem_linearLieSubalgebra_iff_mem_linearLieAlgebra G).2
      (h𝔞.mem_linearLieAlgebra H₀ hH₀.mem)) hZ
  have hV : V = ⨆ c, V ⊓ D.eigenspace c := by
    have h := Submodule.inf_iSup_genEigenspace hDV 1
    rwa [show ⨆ c, D.genEigenspace c 1 = ⊤ from
      (h𝔞.isHermitian hH₀.mem).iSup_eigenspace_mulLeft_sub_mulRight_eq_top, inf_top_eq] at h
  rw [hV]
  refine iSup_le fun c Z ⟨hZ, hZc⟩ ↦ ?_
  replace hZc : H₀ * Z - Z * H₀ = c • Z := End.mem_eigenspace_iff.1 hZc
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · -- `Z = (Z - Zᵀ) + Zᵀ`, and `Zᵀ` is an eigenvector of eigenvalue `-c > 0`.
    have hZT : H₀ * Zᵀ - Zᵀ * H₀ = (-c) • Zᵀ := by
      have h1 := congrArg transpose hZc
      rw [transpose_sub, transpose_mul, transpose_mul, h𝔞.isSymm H₀ hH₀.mem, transpose_smul] at h1
      rw [neg_smul, ← h1, neg_sub]
    exact Submodule.mem_sup.2 ⟨Z - Zᵀ, hskew _ (V.sub_mem hZ (hVT Z hZ)) (by simp), Zᵀ,
      hpos _ (hVT Z hZ) (-c) (neg_pos.2 hc) hZT, sub_add_cancel _ _⟩
  · -- `Z` commutes with `H₀`, so with `𝔞`; its symmetric part lies in `𝔞`.
    rw [zero_smul, sub_eq_zero] at hZc
    have hsymm := h𝔞.smul_add_transpose_mem hstar hH₀ hZ hZc.symm
    refine Submodule.mem_sup.2 ⟨(2⁻¹ : ℝ) • (Z - Zᵀ),
      hskew _ (V.smul_mem _ (V.sub_mem hZ (hVT Z hZ))) ?_, _, h𝔞F hsymm, ?_⟩
    · rw [transpose_smul, transpose_sub, transpose_transpose, ← smul_neg, neg_sub]
    · rw [← smul_add, sub_add_add_cancel, ← two_smul ℝ Z, smul_smul, inv_mul_cancel₀ two_ne_zero,
        one_smul]
  · exact Submodule.mem_sup_right (hpos Z hZ c hc hZc)

/-- **`G = K * P`**: for a closed transpose-stable subgroup `G` of `GL m ℝ` with finitely many
connected components, a maximal abelian subspace `𝔞` of the symmetric part of its Lie algebra and a
regular element `H₀`, every element of `G` is `k * p` with `k` an orthogonal element of `G` and `p`
in the minimal parabolic subgroup. -/
theorem exists_mul_eq (hG : IsClosed (G : Set (GL m ℝ))) (hstar : ∀ g ∈ G, star g ∈ G)
    (hfin : Finite (ConnectedComponents G)) (hH₀ : G.IsRegularElement 𝔞 H₀) {g : GL m ℝ}
    (hg : g ∈ G) :
    ∃ k ∈ G ⊓ unitarySubgroup (GL m ℝ), ∃ p ∈ G.minimalParabolic 𝔞 H₀, k * p = g := by
  -- `g = k * exp X`, and `exp X` lies in the identity component of `G`.
  obtain ⟨⟨k, X⟩, hkX, -⟩ := existsUnique_unitary_mul_exp_of_isClosed hG hstar hfin hg
  have hXG : TauCeti.expUnit (X : Matrix m m ℝ) ∈ G.ambientConnectedComponentOfOne := by
    have hX := (mem_linearLieSubalgebra_iff hG).1 (mem_hermitianLieSubmodule.1 X.property).2
    have hc : Continuous fun t : ℝ ↦ TauCeti.expUnit (t • (X : Matrix m m ℝ)) :=
      TauCeti.continuous_expUnit.comp (continuous_id.smul continuous_const)
    rw [← SetLike.mem_coe, coe_ambientConnectedComponentOfOne]
    refine (isPreconnected_range hc).subset_connectedComponentIn ⟨0, by simp⟩ ?_ ⟨1, by simp⟩
    rintro _ ⟨t, rfl⟩
    exact mem_linearLieAlgebra_iff.1 hX t
  obtain ⟨k', hk', p, hp, hkp⟩ := exists_mul_eq_of_mem_ambientConnectedComponentOfOne hG
    (K := G ⊓ unitarySubgroup (GL m ℝ)) (isCompact_unitarySubgroup.inter_left hG)
    inf_le_left (h𝔞.linearLieSubalgebra_le_sup_minimalParabolic hstar hH₀) hXG
  have hk : Unitary.toUnits (k : unitaryGroup m ℝ) ∈ G ⊓ unitarySubgroup (GL m ℝ) :=
    mem_inf.2 ⟨mem_unitaryPart.1 k.property,
      TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.2 (k : unitaryGroup m ℝ).property⟩
  refine ⟨_, mul_mem hk hk', p, hp, Units.ext ?_⟩
  rw [mul_assoc, hkp, hkX, Units.val_mul, TauCeti.expUnit_coe]
  rfl

/-- **The minimal parabolic subgroup contains the centre of `G`.** The polar factors of a central
`z` commute with `𝔞`, so the symmetric one is the exponential of an element of `𝔞` and the
orthogonal one lies in `M`. -/
theorem mem_minimalParabolic_of_forall_commute (hG : IsClosed (G : Set (GL m ℝ)))
    (hstar : ∀ g ∈ G, star g ∈ G) (hfin : Finite (ConnectedComponents G)) {z : GL m ℝ}
    (hz : z ∈ G) (hzc : ∀ g ∈ G, Commute z g) : z ∈ G.minimalParabolic 𝔞 H₀ := by
  obtain ⟨⟨k, X⟩, hkX, -⟩ := existsUnique_unitary_mul_exp_of_isClosed hG hstar hfin hz
  have hXG := mem_hermitianLieSubmodule.1 X.property
  have hXl := (mem_linearLieSubalgebra_iff hG).1 hXG.2
  have hXh := Matrix.isHermitian_iff_isSelfAdjoint.2 hXG.1
  let k' : GL m ℝ := Unitary.toUnits (k : unitaryGroup m ℝ)
  have hk'u : k' ∈ unitarySubgroup (GL m ℝ) :=
    TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.2 (k : unitaryGroup m ℝ).property
  have hzk : z = k' * TauCeti.expUnit (X : Matrix m m ℝ) := Units.ext (by
    rw [hkX, Units.val_mul, TauCeti.expUnit_coe]; rfl)
  -- `z` commutes with `𝔞`, hence so does `star z * z = exp (2 X)`.
  have hzH (H) (hH : H ∈ 𝔞) : Commute (z : Matrix m m ℝ) H := by
    refine (h𝔞.isHermitian hH).commute_exp_iff.1 ?_
    rw [← TauCeti.expUnit_coe]
    exact congrArg Units.val (hzc _ (h𝔞.expUnit_mem hH)).eq
  have hzHs (H) (hH : H ∈ 𝔞) : Commute (star (z : Matrix m m ℝ)) H := by
    have := (hzH H hH).star_star
    rwa [(h𝔞.isSelfAdjoint hH).star_eq] at this
  have hXH (H) (hH : H ∈ 𝔞) : Commute (X : Matrix m m ℝ) H := by
    have h1 : star (z : Matrix m m ℝ) * z =
        NormedSpace.exp ((2 : ℝ) • (X : Matrix m m ℝ)) := by
      have hu : star ((k : unitaryGroup m ℝ) : Matrix m m ℝ) * (k : unitaryGroup m ℝ) = 1 :=
        Unitary.coe_star_mul_self _
      rw [hkX, star_mul, (hXh.exp.isSelfAdjoint).star_eq, mul_assoc, ← mul_assoc (star _), hu,
        one_mul, two_smul, NormedSpace.exp_add_of_commute (Commute.refl _)]
    have h2 : ((2 : ℝ) • (X : Matrix m m ℝ)).IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, star_trivial, hXh.eq]
    have h3 := h2.commute_exp_iff.1 (h1 ▸ ((hzHs H hH).mul_left (hzH H hH)).symm)
    simpa using (h3.smul_right (2⁻¹ : ℝ)).symm
  have hX𝔞 : (X : Matrix m m ℝ) ∈ 𝔞 := h𝔞.mem_of_forall_commute _ hXl
    ((conjTranspose_eq_transpose_of_trivial _).symm.trans hXh) hXH
  rw [hzk]
  refine mul_mem (orthogonalCentralizer_le_minimalParabolic G 𝔞 H₀
    (mem_orthogonalCentralizer.2 ⟨mem_unitaryPart.1 k.property, hk'u, fun H hH ↦ ?_⟩))
    (expUnit_mem_minimalParabolic hX𝔞)
  have h1 : (k' : Matrix m m ℝ) = z * NormedSpace.exp (-(X : Matrix m m ℝ)) := by
    rw [hzk, Units.val_mul, TauCeti.expUnit_coe, mul_assoc, Matrix.exp_mul_exp_neg, mul_one]
  rw [h1]
  exact (hzH H hH).mul_left (hXH H hH).neg_left.exp_left

end IsMaximalAbelianSymmetric

end Subgroup
