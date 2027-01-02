/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.DynamicUnipotent
public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.MaximalAbelian
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Geometry.Lie.Exponential.Matrix.Basic
import TauCeti.Geometry.Lie.Subgroup.ProductNeighborhood
import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# The minimal parabolic subgroup of a self-adjoint linear group

Let `G` be a subgroup of `GL m ℝ`, let `𝔞` be a maximal abelian subspace of the symmetric
part of its Lie algebra `𝔤` (`Subgroup.IsMaximalAbelianSymmetric`), and let `H₀ ∈ 𝔞`. Put

* `K = G ⊓ unitarySubgroup (GL m ℝ)`, the orthogonal elements of `G`;
* `M = G.orthogonalCentralizer 𝔞`, the elements of `K` commuting with `𝔞`;
* `N = G.dynamicUnipotent H₀`, the `u ∈ G` with `exp (-t H₀) * u * exp (t H₀) → 1` as `t → ∞`.

This file defines `P = M * exp 𝔞 * N` (`Subgroup.minimalParabolic`), which is the minimal parabolic
subgroup attached to `𝔞` and `H₀` when `H₀` is regular (`Subgroup.IsRegularElement`), and proves its
Langlands decomposition, for any `H₀ ∈ 𝔞`: `(k, H, u) ↦ k * exp H * u` is a homeomorphism from
`M × 𝔞 × N` onto `P`. The group `P` is closed when `G` is, meets its image under `θ g = (g⁻¹)ᵀ` in
`M * exp 𝔞`, and meets `K` in `M`. When `G` is stable under transposition and contains the line
`t ↦ exp (t x)` through every symmetric `x` with `exp x ∈ G` (for instance when `G` is closed with
finitely many components), the centralizer of `𝔞` in `G` is `M * exp 𝔞`, and `G = K * P` if
moreover `G` is closed and `H₀` is regular. No connectedness of `G` is assumed.

`P` lies in the dynamic parabolic subgroup `Q` of `H₀`. The inclusion can be strict when `H₀` is not
regular: for `G = GL m ℝ`, `𝔞` the diagonal matrices and `H₀ = 0`, `Q` is `G` and `P` is the group
of invertible diagonal matrices. For `GL m ℝ` and regular `H₀` the two agree, but for a disconnected
`G` the inclusion can be strict even then: `Q` contains the elements of `K` normalizing `𝔞` and
fixing `H₀`, and not all of these need commute with `𝔞`. This is why `P` is defined by the product
`M * exp 𝔞 * N`.

The proofs reduce to the Levi decomposition of `Q` and the polar decomposition of `GL m ℝ`. The Levi
factor of an element of `Q` is its block-diagonal part in an eigenbasis of `H₀`, so it depends
continuously on the element (`Subgroup.exists_continuous_dynamicLevi_factor`); for elements of `P`
it is `k * exp H`, whose polar coordinates are `k` and `H`. For `G = K * P`, the eigenspaces of
`ad H₀` give `𝔤 ≤ 𝔨 + Lie P`, so `K * P` contains the identity component of `G`
(`Subgroup.exists_mul_eq_of_mem_ambientConnectedComponentOfOne`), and `G` is `K` times its identity
component by the polar decomposition.

## Main definitions

* `Subgroup.minimalParabolic`: the subgroup `P = M * exp 𝔞 * N`, the minimal parabolic subgroup when
  `H₀` is regular.
* `Subgroup.IsMaximalAbelianSymmetric.minimalParabolicHomeomorph`: the Langlands decomposition
  `M × 𝔞 × N ≃ₜ P`.

## Main results

All in the namespace `Subgroup.IsMaximalAbelianSymmetric`:

* `mem_minimalParabolic`, `existsUnique_mul_expUnit_mul`: the elements of `P` are the products
  `k * exp H * u`, with unique factors.
* `isClosed_minimalParabolic`: `P` is closed.
* `exists_mul_expUnit_eq_of_mem_dynamicParabolic_neg`: the elements of `P` in the dynamic parabolic
  subgroup of `-H₀` lie in `M * exp 𝔞`.
* `mem_minimalParabolic_inf_map_inverseTranspose`: `P ∩ θ P = M * exp 𝔞`.
* `eq_of_forall_expUnit_mem_minimalParabolic`: if `P` contains `exp 𝔞'`, for a maximal abelian
  subspace `𝔞'`, then `𝔞' = 𝔞`.
* `unitarySubgroup_inf_minimalParabolic`: `K ∩ P = M`.
* `mem_linearLieSubalgebra_minimalParabolic_of_nonneg`: for regular `H₀`, the eigenvectors of
  `ad H₀` in `𝔤` with nonnegative eigenvalue lie in `Lie P`.
* `linearLieSubalgebra_le_sup_minimalParabolic`, `exists_mul_eq`: `𝔤 ≤ 𝔨 + Lie P` and `G = K * P`.
* `linearLieSubalgebra_le_sup_dynamicUnipotent_neg`: `𝔤 ≤ Lie N⁻ + Lie P`, for the opposite
  unipotent group `N⁻ = G.dynamicUnipotent (-H₀)`.
* `dynamicUnipotent_neg_inf_minimalParabolic`, `eq_and_eq_of_dynamicUnipotent_neg_mul_eq`:
  `N⁻ ∩ P = 1`, so the factors of `v * p` with `v ∈ N⁻` and `p ∈ P` are unique.
* `eventually_exists_dynamicUnipotent_neg_mul_eq`: for closed `G`, the elements of `G` near `w ∈ G`
  lie in `w * N⁻ * P`.
* `exists_mul_expUnit_eq_of_forall_commute_star_mul_self`: if `zᵀ * z` commutes with `𝔞`, then
  `z = k * exp X` with `k ∈ K` and `X ∈ 𝔞`.
* `exists_mul_expUnit_eq_iff_forall_commute`: the centralizer of `𝔞` in `G` is `M * exp 𝔞`.
* `mem_minimalParabolic_of_forall_commute`, `mem_minimalParabolic_of_mem_centralizer`: `P`
  contains the centralizer of `𝔞` in `G`, and the centre of `G`.

Outside that namespace, `Subgroup.map_inverseTranspose_minimalParabolic` says that, for `G` stable
under transposition, `θ` carries the group `P` of `H₀` to that of `-H₀`,
`Subgroup.minimalParabolic_smul` says that an orthogonal `k` in the normalizer of `G` carries the
group `P` of `(𝔞, H₀)` to that of `(k * 𝔞 * k⁻¹, k * H₀ * k⁻¹)`, and
`Subgroup.minimalParabolic_bot` computes `P` for `𝔞 = 0` and `H₀ = 0`: it is `K`, which shows that
the maximality of `𝔞` is needed for `P` to contain the centre.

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

/-! ### The minimal parabolic subgroup -/

/-- The group `P = M * exp 𝔞 * N`, where `M = G.orthogonalCentralizer 𝔞` and
`N = G.dynamicUnipotent H₀`. It is the **minimal parabolic subgroup** attached to `𝔞` and `H₀` only
when `𝔞` is a maximal abelian subspace of the symmetric part of the Lie algebra of `G`
(`Subgroup.IsMaximalAbelianSymmetric`) and `H₀` is a regular element of `𝔞`
(`Subgroup.IsRegularElement`).

The definition makes sense for all arguments, as the subgroup generated by `M`, `exp 𝔞` and `N`.
For `𝔞` maximal abelian and any `H₀ ∈ 𝔞` it is the set of products `k * exp H * u`
(`Subgroup.IsMaximalAbelianSymmetric.mem_minimalParabolic`), but for `H₀` not regular it need not be
a parabolic subgroup: for `G = GL m ℝ`, `𝔞` the diagonal matrices and `H₀ = 0` it is the group of
invertible diagonal matrices. -/
def minimalParabolic (G : Subgroup (GL m ℝ)) (𝔞 : Submodule ℝ (Matrix m m ℝ))
    (H₀ : Matrix m m ℝ) : Subgroup (GL m ℝ) :=
  G.orthogonalCentralizer 𝔞 ⊔ closure (TauCeti.expUnit '' (𝔞 : Set (Matrix m m ℝ))) ⊔
    G.dynamicUnipotent H₀

variable {G : Subgroup (GL m ℝ)} {𝔞 : Submodule ℝ (Matrix m m ℝ)} {H₀ : Matrix m m ℝ}

/-- `P` is the subgroup generated by `M`, `exp 𝔞` and `N`. -/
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

/-- The group `P` is monotone in `G`. -/
theorem minimalParabolic_mono {G' : Subgroup (GL m ℝ)} (h : G' ≤ G)
    (𝔞 : Submodule ℝ (Matrix m m ℝ)) (H₀ : Matrix m m ℝ) :
    G'.minimalParabolic 𝔞 H₀ ≤ G.minimalParabolic 𝔞 H₀ := by
  rw [minimalParabolic_def, minimalParabolic_def]
  refine sup_le_sup (sup_le_sup_right (fun k hk ↦ ?_) _) (dynamicUnipotent_mono h H₀)
  rw [mem_orthogonalCentralizer] at hk ⊢
  exact ⟨h hk.1, hk.2⟩

variable (G) in
/-- For `𝔞 = 0` and `H₀ = 0`, the group `P` is the orthogonal part of `G`. For `G = GL m ℝ` this
misses the central `2 • 1`, so maximality of `𝔞` is needed for `P` to contain the centre. -/
theorem minimalParabolic_bot : G.minimalParabolic ⊥ 0 = G ⊓ unitarySubgroup (GL m ℝ) := by
  have hN : G.dynamicUnipotent 0 = ⊥ := by
    refine (eq_bot_iff_forall _).2 fun u hu ↦ ?_
    have h1 : u ∈ G.dynamicLevi 0 ⊓ G.dynamicUnipotent 0 :=
      mem_inf.2 ⟨mem_dynamicLevi.2 ⟨dynamicUnipotent_le G 0 hu, Commute.zero_right _⟩, hu⟩
    rwa [dynamicLevi_inf_dynamicUnipotent, mem_bot] at h1
  rw [minimalParabolic_def, hN, sup_bot_eq]
  simp

/-- **`θ P(H₀) = P(-H₀)`**, for `θ g = (g⁻¹)ᵀ`: if `G` is stable under transposition, and `H₀` and
the elements of `𝔞` are symmetric, then the inverse transpose carries the group generated by `M`,
`exp 𝔞` and the dynamic unipotent subgroup of `H₀` to that of `-H₀`. -/
theorem map_inverseTranspose_minimalParabolic (hstar : ∀ g ∈ G, star g ∈ G)
    (h𝔞 : ∀ H ∈ 𝔞, H.IsSymm) (hH₀ : H₀.IsSymm) :
    (G.minimalParabolic 𝔞 H₀).map inverseTranspose.toMonoidHom = G.minimalParabolic 𝔞 (-H₀) := by
  have hM : (G.orthogonalCentralizer 𝔞).map inverseTranspose.toMonoidHom =
      G.orthogonalCentralizer 𝔞 := by
    have hθ (k : GL m ℝ) (hk : k ∈ G.orthogonalCentralizer 𝔞) : inverseTranspose k = k :=
      (TauCeti.mem_unitarySubgroup_GL_iff_inverseTranspose_eq_self k).1
        (mem_orthogonalCentralizer.1 hk).2.1
    exact le_antisymm (map_le_iff_le_comap.2 fun k hk ↦ mem_comap.2 ((hθ k hk).symm ▸ hk))
      fun k hk ↦ mem_map.2 ⟨k, hk, hθ k hk⟩
  have hA : inverseTranspose.toMonoidHom '' (TauCeti.expUnit '' (𝔞 : Set (Matrix m m ℝ))) =
      TauCeti.expUnit '' (𝔞 : Set (Matrix m m ℝ)) := by
    have hexp {H : Matrix m m ℝ} (hH : H ∈ 𝔞) :
        inverseTranspose (TauCeti.expUnit H) = TauCeti.expUnit (-H) := by
      rw [inverseTranspose_expUnit_l2, (h𝔞 H hH).eq]
    rw [Set.image_image]
    ext g
    constructor
    · rintro ⟨H, hH, rfl⟩
      exact ⟨-H, neg_mem hH, (hexp hH).symm⟩
    · rintro ⟨H, hH, rfl⟩
      exact ⟨-H, neg_mem hH, (hexp (neg_mem hH)).trans (by rw [neg_neg])⟩
  rw [minimalParabolic_def, minimalParabolic_def, map_sup, map_sup, MonoidHom.map_closure, hM, hA,
    map_inverseTranspose_dynamicUnipotent_of_isSymm
      (fun _ ↦ inverseTranspose_mem_of_star_mem hstar) hH₀]

open scoped Pointwise in
/-- **Transport of `P`**: for an orthogonal `k` in the normalizer of `G`, the group `P` of
`k * 𝔞 * k⁻¹` and `k * H₀ * k⁻¹`, generated by `M`, `exp 𝔞` and `N`, is the conjugate by `k` of that
of `𝔞` and `H₀`. -/
theorem minimalParabolic_smul {k : GL m ℝ} (hk : k ∈ normalizer (G : Set (GL m ℝ)))
    (hkU : k ∈ unitarySubgroup (GL m ℝ)) :
    G.minimalParabolic (ConjAct.toConjAct k • 𝔞) (ConjAct.toConjAct k • H₀) =
      ConjAct.toConjAct k • G.minimalParabolic 𝔞 H₀ := by
  have hA : TauCeti.expUnit '' ((ConjAct.toConjAct k • 𝔞 : Submodule ℝ (Matrix m m ℝ)) :
      Set (Matrix m m ℝ)) = ConjAct.toConjAct k • TauCeti.expUnit '' (𝔞 : Set (Matrix m m ℝ)) := by
    rw [Submodule.coe_pointwise_smul, ← Set.image_smul, ← Set.image_smul, Set.image_image,
      Set.image_image]
    refine Set.image_congr fun H _ ↦ ?_
    rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, TauCeti.expUnit_units_conj,
      ConjAct.toConjAct_smul]
  rw [minimalParabolic_def, minimalParabolic_def, smul_sup, smul_sup, smul_closure, hA,
    dynamicUnipotent_smul hk, Submodule.coe_pointwise_smul, orthogonalCentralizer_smul hk hkU]

namespace IsMaximalAbelianSymmetric

variable (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞)
include h𝔞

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

/-- `M * exp 𝔞` normalizes the dynamic unipotent subgroup of each element of `𝔞`. -/
theorem mul_expUnit_conj_mem_dynamicUnipotent (hH₀ : H₀ ∈ 𝔞) {k : GL m ℝ}
    (hk : k ∈ G.orthogonalCentralizer 𝔞) {H : Matrix m m ℝ} (hH : H ∈ 𝔞) {u : GL m ℝ}
    (hu : u ∈ G.dynamicUnipotent H₀) :
    k * TauCeti.expUnit H * u * (k * TauCeti.expUnit H)⁻¹ ∈ G.dynamicUnipotent H₀ :=
  mul_mul_inv_mem_dynamicUnipotent
    (dynamicLevi_le_dynamicParabolic G H₀ (h𝔞.mul_expUnit_mem_dynamicLevi hH₀ hk hH)) hu

/-- **`P = M * exp 𝔞 * N`**: for any `H₀ ∈ 𝔞`, regular or not, the elements of `P` are the products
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

/-- `P` lies in the dynamic parabolic subgroup of `H₀`. The inclusion can be strict when
`H₀` is not regular, and for disconnected `G` also when it is. -/
theorem minimalParabolic_le_dynamicParabolic (hH₀ : H₀ ∈ 𝔞) :
    G.minimalParabolic 𝔞 H₀ ≤ G.dynamicParabolic H₀ := by
  intro g hg
  obtain ⟨k, hk, H, hH, u, hu, rfl⟩ := (h𝔞.mem_minimalParabolic hH₀).1 hg
  exact mul_mem (dynamicLevi_le_dynamicParabolic G H₀ (h𝔞.mul_expUnit_mem_dynamicLevi hH₀ hk hH))
    (dynamicUnipotent_le_dynamicParabolic G H₀ hu)

/-- `P` lies in `G`. -/
theorem minimalParabolic_le (hH₀ : H₀ ∈ 𝔞) : G.minimalParabolic 𝔞 H₀ ≤ G :=
  (h𝔞.minimalParabolic_le_dynamicParabolic hH₀).trans (dynamicParabolic_le G H₀)

/-- **`N⁻ ∩ P = 1`**, for the opposite unipotent group `N⁻ = G.dynamicUnipotent (-H₀)` and any
`H₀ ∈ 𝔞`. -/
theorem dynamicUnipotent_neg_inf_minimalParabolic (hH₀ : H₀ ∈ 𝔞) :
    G.dynamicUnipotent (-H₀) ⊓ G.minimalParabolic 𝔞 H₀ = ⊥ := by
  rw [eq_bot_iff, ← dynamicParabolic_inf_dynamicUnipotent_neg G H₀, inf_comm]
  exact inf_le_inf_right _ (h𝔞.minimalParabolic_le_dynamicParabolic hH₀)

/-- The factors of `v * p` with `v ∈ N⁻ = G.dynamicUnipotent (-H₀)` and `p ∈ P` are unique. -/
theorem eq_and_eq_of_dynamicUnipotent_neg_mul_eq (hH₀ : H₀ ∈ 𝔞) {v v' p p' : GL m ℝ}
    (hv : v ∈ G.dynamicUnipotent (-H₀)) (hv' : v' ∈ G.dynamicUnipotent (-H₀))
    (hp : p ∈ G.minimalParabolic 𝔞 H₀) (hp' : p' ∈ G.minimalParabolic 𝔞 H₀)
    (h : v * p = v' * p') : v = v' ∧ p = p' := by
  have h1 := mul_injective_of_disjoint
    (_root_.disjoint_iff.2 (h𝔞.dynamicUnipotent_neg_inf_minimalParabolic hH₀))
    (a₁ := (⟨v, hv⟩, ⟨p, hp⟩)) (a₂ := (⟨v', hv'⟩, ⟨p', hp'⟩)) h
  simpa using h1

/-! ### Uniqueness and topology of the Langlands decomposition -/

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
`H ∈ 𝔞` and `u ∈ N` of an element `k * exp H * u` of `P` are unique. -/
theorem eq_and_eq_and_eq_of_mul_expUnit_mul_eq (hH₀ : H₀ ∈ 𝔞) {k k' : GL m ℝ}
    (hk : k ∈ G.orthogonalCentralizer 𝔞) (hk' : k' ∈ G.orthogonalCentralizer 𝔞)
    {H H' : Matrix m m ℝ} (hH : H ∈ 𝔞) (hH' : H' ∈ 𝔞) {u u' : GL m ℝ}
    (hu : u ∈ G.dynamicUnipotent H₀) (hu' : u' ∈ G.dynamicUnipotent H₀)
    (h : k * TauCeti.expUnit H * u = k' * TauCeti.expUnit H' * u') :
    k = k' ∧ H = H' ∧ u = u' := by
  -- `k * exp H` and `k' * exp H'` are both the Levi factor of the same element.
  have hl : k' * TauCeti.expUnit H' = k * TauCeti.expUnit H :=
    eq_of_inv_mul_mul_mem_dynamicUnipotent (h𝔞.mul_expUnit_mem_dynamicLevi hH₀ hk hH)
      (h𝔞.mul_expUnit_mem_dynamicLevi hH₀ hk' hH') hu (by rw [h, inv_mul_cancel_left]; exact hu')
  obtain ⟨rfl, rfl⟩ := h𝔞.eq_and_eq_of_mul_expUnit_eq hk' hk hH' hH hl
  exact ⟨rfl, rfl, mul_left_cancel h⟩

/-- **The Langlands decomposition `P = M * exp 𝔞 * N`**: every element of `P` is
`k * exp H * u` for unique `k ∈ M`, `H ∈ 𝔞` and `u ∈ N`. -/
theorem existsUnique_mul_expUnit_mul (hH₀ : H₀ ∈ 𝔞) {g : GL m ℝ}
    (hg : g ∈ G.minimalParabolic 𝔞 H₀) :
    ∃! p : G.orthogonalCentralizer 𝔞 × 𝔞 × G.dynamicUnipotent H₀,
      (p.1 : GL m ℝ) * TauCeti.expUnit (p.2.1 : Matrix m m ℝ) * p.2.2 = g := by
  obtain ⟨k, hk, H, hH, u, hu, rfl⟩ := (h𝔞.mem_minimalParabolic hH₀).1 hg
  refine ⟨(⟨k, hk⟩, ⟨H, hH⟩, ⟨u, hu⟩), rfl, fun p hp ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := h𝔞.eq_and_eq_and_eq_of_mul_expUnit_mul_eq hH₀ p.1.property hk
    p.2.1.property hH p.2.2.property hu hp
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

/-- A Levi factor `L` of the dynamic parabolic subgroup of `H₀` in `GL m ℝ` sends `k * exp H * u`,
for `k ∈ M`, `H ∈ 𝔞` and `u ∈ N`, to `k * exp H`. -/
private theorem levi_eq_mul_expUnit (hH₀ : H₀ ∈ 𝔞)
    {L : (⊤ : Subgroup (GL m ℝ)).dynamicParabolic H₀ → GL m ℝ}
    (hL : ∀ q, L q ∈ (⊤ : Subgroup (GL m ℝ)).dynamicLevi H₀ ∧
      (L q)⁻¹ * q ∈ (⊤ : Subgroup (GL m ℝ)).dynamicUnipotent H₀)
    {k : GL m ℝ} (hk : k ∈ G.orthogonalCentralizer 𝔞) {H : Matrix m m ℝ} (hH : H ∈ 𝔞)
    {u : GL m ℝ} (hu : u ∈ G.dynamicUnipotent H₀) {q : (⊤ : Subgroup (GL m ℝ)).dynamicParabolic H₀}
    (hq : (q : GL m ℝ) = k * TauCeti.expUnit H * u) : L q = k * TauCeti.expUnit H :=
  eq_of_inv_mul_mul_mem_dynamicUnipotent
    (dynamicLevi_mono le_top H₀ (h𝔞.mul_expUnit_mem_dynamicLevi hH₀ hk hH)) (hL q).1
    (dynamicUnipotent_mono le_top H₀ hu) (by rw [← hq]; exact (hL q).2)

/-- **`P` is closed when `G` is**, for any `H₀ ∈ 𝔞`. -/
theorem isClosed_minimalParabolic (hG : IsClosed (G : Set (GL m ℝ))) (hH₀ : H₀ ∈ 𝔞) :
    IsClosed (G.minimalParabolic 𝔞 H₀ : Set (GL m ℝ)) := by
  obtain ⟨L, hLc, hL⟩ := exists_continuous_dynamicLevi_factor isClosed_univ (h𝔞.isSymm H₀ hH₀)
    (exists_mem_top_eq_exp_mul_mul_exp H₀)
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
        ⟨_, dynamicParabolic_mono le_top H₀ (h𝔞.minimalParabolic_le_dynamicParabolic hH₀ hg)⟩
      have hLq : L q = k * TauCeti.expUnit H := h𝔞.levi_eq_mul_expUnit hH₀ hL hk hH hu rfl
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
  obtain ⟨L, hLc, hL⟩ := exists_continuous_dynamicLevi_factor isClosed_univ (h𝔞.isSymm H₀ hH₀)
    (exists_mem_top_eq_exp_mul_mul_exp H₀)
  let ι : G.minimalParabolic 𝔞 H₀ → (⊤ : Subgroup (GL m ℝ)).dynamicParabolic H₀ :=
    inclusion ((h𝔞.minimalParabolic_le_dynamicParabolic hH₀).trans
      (dynamicParabolic_mono le_top H₀))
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
      h𝔞.levi_eq_mul_expUnit hH₀ hL p.1.property p.2.1.property p.2.2.property rfl
    have he := (Homeomorph.symm_apply_eq _).2
      (h𝔞.unitaryCartanHomeomorph_apply p.1.property p.2.1.property).symm
    have hp : (h𝔞.langlandsMap hH₀ p : GL m ℝ) =
      p.1 * TauCeti.expUnit (p.2.1 : Matrix m m ℝ) * p.2.2 := rfl
    simp only [Function.comp_apply, ψ, e, hLp, he, hp, inv_mul_cancel_left, Prod.map]

/-- **The Langlands decomposition of `P`** for a subgroup `G` of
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

/-- An element of `P` lying in the dynamic parabolic subgroup of `-H₀` in `GL m ℝ` lies in
`M * exp 𝔞`. -/
theorem exists_mul_expUnit_eq_of_mem_dynamicParabolic_neg (hH₀ : H₀ ∈ 𝔞) {g : GL m ℝ}
    (hg : g ∈ G.minimalParabolic 𝔞 H₀)
    (hg' : g ∈ (⊤ : Subgroup (GL m ℝ)).dynamicParabolic (-H₀)) :
    ∃ k ∈ G.orthogonalCentralizer 𝔞, ∃ H ∈ 𝔞, k * TauCeti.expUnit H = g := by
  obtain ⟨k, hk, H, hH, u, hu, rfl⟩ := (h𝔞.mem_minimalParabolic hH₀).1 hg
  have hl := dynamicLevi_mono le_top H₀ (h𝔞.mul_expUnit_mem_dynamicLevi hH₀ hk hH)
  have h1 : k * TauCeti.expUnit H * u ∈ (⊤ : Subgroup (GL m ℝ)).dynamicLevi H₀ := by
    rw [← dynamicParabolic_inf_map_inverseTranspose (fun _ _ ↦ mem_top _) (h𝔞.isSymm H₀ hH₀),
      map_inverseTranspose_dynamicParabolic_of_isSymm (fun _ _ ↦ mem_top _) (h𝔞.isSymm H₀ hH₀)]
    exact ⟨dynamicParabolic_mono le_top H₀ (h𝔞.minimalParabolic_le_dynamicParabolic hH₀ hg), hg'⟩
  have h2 : u ∈
      (⊤ : Subgroup (GL m ℝ)).dynamicLevi H₀ ⊓ (⊤ : Subgroup (GL m ℝ)).dynamicUnipotent H₀ :=
    mem_inf.2 ⟨(mul_mem_cancel_left hl).1 h1, dynamicUnipotent_mono le_top H₀ hu⟩
  rw [dynamicLevi_inf_dynamicUnipotent, mem_bot] at h2
  exact ⟨k, hk, H, hH, by rw [h2, mul_one]⟩

/-- **`P ∩ θ P = M * exp 𝔞`**, for the inverse transpose `θ g = (g⁻¹)ᵀ`. -/
theorem mem_minimalParabolic_inf_map_inverseTranspose (hH₀ : H₀ ∈ 𝔞) {g : GL m ℝ} :
    g ∈ G.minimalParabolic 𝔞 H₀ ⊓
        (G.minimalParabolic 𝔞 H₀).map inverseTranspose.toMonoidHom ↔
      ∃ k ∈ G.orthogonalCentralizer 𝔞, ∃ H ∈ 𝔞, k * TauCeti.expUnit H = g := by
  constructor
  · rintro ⟨hg, hgθ⟩
    refine h𝔞.exists_mul_expUnit_eq_of_mem_dynamicParabolic_neg hH₀ hg ?_
    rw [← map_inverseTranspose_dynamicParabolic_of_isSymm (fun _ _ ↦ mem_top _) (h𝔞.isSymm H₀ hH₀)]
    exact map_mono ((h𝔞.minimalParabolic_le_dynamicParabolic hH₀).trans
      (dynamicParabolic_mono le_top H₀)) hgθ
  · rintro ⟨k, hk, H, hH, rfl⟩
    have hP {H} (hH : H ∈ 𝔞) : k * TauCeti.expUnit H ∈ G.minimalParabolic 𝔞 H₀ :=
      mul_mem (orthogonalCentralizer_le_minimalParabolic G 𝔞 H₀ hk)
        (expUnit_mem_minimalParabolic hH)
    refine mem_inf.2 ⟨hP hH, ?_⟩
    rw [mem_map_equiv, inverseTranspose_symm, map_mul,
      inverseTranspose_expUnit_l2, (h𝔞.isSymm H hH).eq,
      (TauCeti.mem_unitarySubgroup_GL_iff_inverseTranspose_eq_self k).1
        (mem_orthogonalCentralizer.1 hk).2.1]
    exact hP (neg_mem hH)

/-- If the group `P = M * exp 𝔞' * N` contains `exp 𝔞`, for maximal abelian subspaces `𝔞` and `𝔞'`
of the symmetric part of the Lie algebra of `G`, then `𝔞 = 𝔞'`. -/
theorem eq_of_forall_expUnit_mem_minimalParabolic {𝔞' : Submodule ℝ (Matrix m m ℝ)}
    {H₀' : Matrix m m ℝ} (h𝔞' : G.IsMaximalAbelianSymmetric 𝔞') (hH₀' : H₀' ∈ 𝔞')
    (h : ∀ H ∈ 𝔞, TauCeti.expUnit H ∈ G.minimalParabolic 𝔞' H₀') : 𝔞 = 𝔞' := by
  refine h𝔞.eq_of_le h𝔞' fun H hH ↦ ?_
  -- `exp H = θ (exp (-H))` lies in `P ∩ θ P = M * exp 𝔞'`, so it commutes with `𝔞'`.
  have hθ : inverseTranspose (TauCeti.expUnit (-H)) = TauCeti.expUnit H := by
    rw [inverseTranspose_expUnit_l2, (h𝔞.isSymm H hH).neg.eq, neg_neg]
  obtain ⟨k, hk, A, hA, hkA⟩ := (h𝔞'.mem_minimalParabolic_inf_map_inverseTranspose hH₀').1
    (mem_inf.2 ⟨h H hH, mem_map.2 ⟨_, h (-H) (neg_mem hH), hθ⟩⟩)
  refine h𝔞'.mem_of_forall_commute H (h𝔞.mem_linearLieAlgebra H hH) (h𝔞.isSymm H hH)
    fun B hB ↦ ?_
  have hc := (mem_dynamicLevi.1 (h𝔞'.mul_expUnit_mem_dynamicLevi hB hk hA)).2
  rw [hkA, TauCeti.expUnit_coe] at hc
  exact (h𝔞.isSelfAdjoint hH).isHermitian.commute_exp_iff.1 hc.symm |>.symm

/-- **`K ∩ P = M`**: the orthogonal elements of `P` are those of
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
  -- `exp H` is orthogonal and symmetric, so `exp (-H) = exp H`, `-H = H` and `H = 0`.
  have h1 := TauCeti.coe_inv_eq_transpose_of_mem_unitarySubgroup hH1
  rw [← TauCeti.expUnit_neg, TauCeti.expUnit_coe, TauCeti.expUnit_coe, ← exp_transpose,
    h𝔞.isSymm H hH, (h𝔞.isHermitian hH).neg.exp_eq_exp_iff (h𝔞.isHermitian hH)] at h1
  have h2 : (2 : ℝ) • H = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h1]
    exact neg_add_cancel H
  rwa [(smul_eq_zero.1 h2).resolve_left two_ne_zero, TauCeti.expUnit_zero, mul_one]

end IsMaximalAbelianSymmetric

/-! ### The decomposition `G = K * P` -/

namespace IsMaximalAbelianSymmetric

variable (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞)
include h𝔞

/-- For `H₀` regular, the symmetric part of an element of the Lie algebra of `G` commuting with `H₀`
lies in `𝔞`. -/
private theorem smul_add_transpose_mem (hH₀ : G.IsRegularElement 𝔞 H₀) {Z : Matrix m m ℝ}
    (hZ : Z ∈ G.linearLieSubalgebra) (hZT : Zᵀ ∈ G.linearLieSubalgebra) (hc : Commute Z H₀) :
    (2⁻¹ : ℝ) • (Z + Zᵀ) ∈ 𝔞 := by
  have hZ' := mem_linearLieSubalgebra_iff.1 hZ
  have hcomm := hH₀.commute_of_commute Z hZ' hc
  have hcommT (H) (hH : H ∈ 𝔞) : Commute Zᵀ H := by
    have h1 := congrArg transpose (hcomm H hH).eq
    rw [transpose_mul, transpose_mul, h𝔞.isSymm H hH] at h1
    exact h1.symm
  refine h𝔞.mem_of_forall_commute _ (mem_linearLieSubalgebra_iff.1
    (SMulMemClass.smul_mem _ (add_mem hZ hZT))) ?_
    fun H hH ↦ ((hcomm H hH).add_left (hcommT H hH)).smul_left _
  rw [IsSymm, transpose_smul, transpose_add, transpose_transpose, add_comm]

/-- For `H₀` regular, an eigenvector of `ad H₀` in the Lie algebra of `G` with eigenvalue `c ≥ 0`
lies in the Lie algebra of `P`. -/
theorem mem_linearLieSubalgebra_minimalParabolic_of_nonneg (hstar : ∀ g ∈ G, star g ∈ G)
    (hH₀ : G.IsRegularElement 𝔞 H₀) {Z : Matrix m m ℝ} (hZ : Z ∈ G.linearLieSubalgebra) {c : ℝ}
    (hc : 0 ≤ c) (hZc : H₀ * Z - Z * H₀ = c • Z) :
    Z ∈ (G.minimalParabolic 𝔞 H₀).linearLieSubalgebra := by
  have hZ' := mem_linearLieSubalgebra_iff.1 hZ
  rcases hc.eq_or_lt with rfl | hc
  · -- `Z` commutes with `H₀`, so with `𝔞`; its symmetric part lies in `𝔞`, and its skew part in the
    -- Lie algebra of `M`.
    rw [zero_smul, sub_eq_zero] at hZc
    have hZT := transpose_mem_linearLieSubalgebra_l2_opNorm hstar hZ
    have hsymm := h𝔞.smul_add_transpose_mem hH₀ hZ hZT hZc.symm
    have hskew : (2⁻¹ : ℝ) • (Z - Zᵀ) ∈ (G ⊓ unitarySubgroup (GL m ℝ)).linearLieAlgebra :=
      mem_linearLieSubalgebra_iff.1
        (SMulMemClass.smul_mem _
          (sub_transpose_mem_linearLieSubalgebra_inf_unitarySubgroup hstar hZ))
    rw [show Z = (2⁻¹ : ℝ) • (Z - Zᵀ) + (2⁻¹ : ℝ) • (Z + Zᵀ) by module]
    refine add_mem ?_ (mem_linearLieSubalgebra_iff_forall_expUnit_smul_mem.2 fun t ↦
      expUnit_mem_minimalParabolic (𝔞.smul_mem t hsymm))
    refine mem_linearLieSubalgebra_iff_forall_expUnit_smul_mem.2 fun t ↦
      orthogonalCentralizer_le_minimalParabolic G 𝔞 H₀ (mem_orthogonalCentralizer.2 ?_)
    obtain ⟨h1, h2⟩ := mem_inf.1 (mem_linearLieAlgebra_iff.1 hskew t)
    refine ⟨h1, h2, fun H hH ↦ ?_⟩
    have hc1 := hH₀.commute_of_commute Z hZ' hZc.symm H hH
    have hc2 := h𝔞.commute _ hsymm H hH
    rw [TauCeti.expUnit_coe,
      show (2⁻¹ : ℝ) • (Z - Zᵀ) = Z - (2⁻¹ : ℝ) • (Z + Zᵀ) by module]
    exact ((hc1.sub_left hc2).smul_left t).exp_left
  · exact mem_linearLieSubalgebra_iff_forall_expUnit_smul_mem.2 fun t ↦
      dynamicUnipotent_le_minimalParabolic G 𝔞 H₀
        (expUnit_smul_mem_dynamicUnipotent hZ' hc hZc t)

/-- **The Lie algebra of `G` lies in the sum of those of `K = G ∩ O(m)` and of `P`**: for a
subgroup `G` of `GL m ℝ` stable under transposition, a maximal abelian subspace `𝔞` of the symmetric
part of its Lie algebra and a regular element `H₀` of `𝔞`, every element of the Lie algebra of `G`
is the sum of one of the Lie algebra of `K` and one of the Lie algebra of `P`. -/
theorem linearLieSubalgebra_le_sup_minimalParabolic (hstar : ∀ g ∈ G, star g ∈ G)
    (hH₀ : G.IsRegularElement 𝔞 H₀) :
    G.linearLieSubalgebra.toSubmodule ≤
      (G ⊓ unitarySubgroup (GL m ℝ)).linearLieSubalgebra.toSubmodule ⊔
        (G.minimalParabolic 𝔞 H₀).linearLieSubalgebra.toSubmodule := by
  refine linearLieSubalgebra_le_of_forall_eigenvector
    (mem_linearLieSubalgebra_iff.2 (h𝔞.mem_linearLieAlgebra H₀ hH₀.mem)) (h𝔞.isSymm H₀ hH₀.mem)
    fun c Z hZ hZc ↦ ?_
  rcases lt_or_ge c 0 with hc | hc
  · -- `Z = (Z - Zᵀ) + Zᵀ`, and `Zᵀ` is an eigenvector of eigenvalue `-c > 0`.
    have hZT := transpose_mem_linearLieSubalgebra_l2_opNorm hstar hZ
    have hZTc : H₀ * Zᵀ - Zᵀ * H₀ = (-c) • Zᵀ := by
      rw [neg_smul, (h𝔞.isSymm H₀ hH₀.mem).mul_transpose_sub_transpose_mul_eq_neg_smul hZc]
    exact Submodule.mem_sup.2 ⟨Z - Zᵀ,
      sub_transpose_mem_linearLieSubalgebra_inf_unitarySubgroup hstar hZ, Zᵀ,
      h𝔞.mem_linearLieSubalgebra_minimalParabolic_of_nonneg hstar hH₀ hZT (neg_nonneg.2 hc.le) hZTc,
      sub_add_cancel _ _⟩
  · exact Submodule.mem_sup_right
      (h𝔞.mem_linearLieSubalgebra_minimalParabolic_of_nonneg hstar hH₀ hZ hc hZc)

/-- **The Lie algebra of `G` lies in the sum of those of `N⁻` and of `P`**, where
`N⁻ = G.dynamicUnipotent (-H₀)`: for a subgroup `G` of `GL m ℝ` stable under transposition, a
maximal abelian subspace `𝔞` of the symmetric part of its Lie algebra and a regular element `H₀` of
`𝔞`, every element of the Lie algebra of `G` is the sum of one of the Lie algebra of `N⁻` and one of
the Lie algebra of `P`. -/
theorem linearLieSubalgebra_le_sup_dynamicUnipotent_neg (hstar : ∀ g ∈ G, star g ∈ G)
    (hH₀ : G.IsRegularElement 𝔞 H₀) :
    G.linearLieSubalgebra.toSubmodule ≤
      (G.dynamicUnipotent (-H₀)).linearLieSubalgebra.toSubmodule ⊔
        (G.minimalParabolic 𝔞 H₀).linearLieSubalgebra.toSubmodule := by
  refine linearLieSubalgebra_le_of_forall_eigenvector
    (mem_linearLieSubalgebra_iff.2 (h𝔞.mem_linearLieAlgebra H₀ hH₀.mem)) (h𝔞.isSymm H₀ hH₀.mem)
    fun c Z hZ hZc ↦ ?_
  rcases lt_or_ge c 0 with hc | hc
  · refine Submodule.mem_sup_left (mem_linearLieSubalgebra_iff_forall_expUnit_smul_mem.2
      (expUnit_smul_mem_dynamicUnipotent (mem_linearLieSubalgebra_iff.1 hZ) (neg_pos.2 hc) ?_))
    rw [neg_smul, ← hZc, neg_mul, mul_neg]
    abel
  · exact Submodule.mem_sup_right
      (h𝔞.mem_linearLieSubalgebra_minimalParabolic_of_nonneg hstar hH₀ hZ hc hZc)

/-- Near `w ∈ G`, the elements of a closed transpose-stable `G` lie in `w * N⁻ * P`, where
`N⁻ = G.dynamicUnipotent (-H₀)`, with factor in `N⁻` in any given neighbourhood `U` of `1`. -/
theorem eventually_exists_dynamicUnipotent_neg_mul_eq (hG : IsClosed (G : Set (GL m ℝ)))
    (hstar : ∀ g ∈ G, star g ∈ G) (hH₀ : G.IsRegularElement 𝔞 H₀) {w : GL m ℝ} (hw : w ∈ G)
    {U : Set (GL m ℝ)} (hU : U ∈ 𝓝 1) :
    ∀ᶠ g in 𝓝[(G : Set (GL m ℝ))] w, ∃ v ∈ G.dynamicUnipotent (-H₀), v ∈ U ∧
      ∃ p ∈ G.minimalParabolic 𝔞 H₀, v * p = w⁻¹ * g := by
  rw [nhdsWithin_eq_map_subtypeVal hw, eventually_map]
  have h1 : Tendsto (fun g : G ↦ (⟨w, hw⟩ : G)⁻¹ * g) (𝓝 ⟨w, hw⟩) (𝓝 1) :=
    (continuous_const.mul continuous_id).tendsto' _ _ (inv_mul_cancel _)
  exact h1.eventually (eventually_exists_mem_mul_eq_of_linearLieSubalgebra_le_sup hG
    (dynamicUnipotent_le G _) (h𝔞.linearLieSubalgebra_le_sup_dynamicUnipotent_neg hstar hH₀) hU)

/-- **`G = K * P`**: for a closed transpose-stable subgroup `G` of `GL m ℝ` containing the line
`t ↦ exp (t x)` through every symmetric `x` with `exp x ∈ G` (which holds when `G` has finitely many
connected components, `Subgroup.expUnit_smul_mem_of_isClosed`), a maximal abelian subspace `𝔞` of
the symmetric part of its Lie algebra and a regular element `H₀`, every element of `G` is `k * p`
with `k` an orthogonal element of `G` and `p` in the minimal parabolic subgroup. -/
theorem exists_mul_eq (hG : IsClosed (G : Set (GL m ℝ))) (hstar : ∀ g ∈ G, star g ∈ G)
    (hexp : ∀ x : Matrix m m ℝ, IsSelfAdjoint x → TauCeti.expUnit x ∈ G →
      ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G)
    (hH₀ : G.IsRegularElement 𝔞 H₀) {g : GL m ℝ} (hg : g ∈ G) :
    ∃ k ∈ G ⊓ unitarySubgroup (GL m ℝ), ∃ p ∈ G.minimalParabolic 𝔞 H₀, k * p = g := by
  -- `g = k * exp X`, and `exp X` lies in the identity component of `G`.
  obtain ⟨⟨k, X⟩, ⟨hk, hX, -, rfl⟩, -⟩ := existsUnique_mul_expUnit_of_star_mem hstar hexp hg
  obtain ⟨k', hk', p, hp, hkp⟩ := exists_mul_eq_of_mem_ambientConnectedComponentOfOne hG
    (K := G ⊓ unitarySubgroup (GL m ℝ)) (isCompact_unitarySubgroup.inter_left hG)
    inf_le_left (h𝔞.linearLieSubalgebra_le_sup_minimalParabolic hstar hH₀)
    (expUnit_mem_ambientConnectedComponentOfOne hX)
  exact ⟨_, mul_mem hk hk', p, hp, by rw [mul_assoc, hkp]⟩

/-- **Polar factors when `zᵀ * z` commutes with `𝔞`**: for a subgroup `G` of `GL m ℝ` stable under
transposition and containing the line `t ↦ exp (t x)` through every symmetric `x` with `exp x ∈ G`,
and a maximal abelian subspace `𝔞` of the symmetric part of its Lie algebra, an element `z ∈ G` for
which `zᵀ * z` commutes with `𝔞` is `k * exp X` with `k` orthogonal in `G` and `X ∈ 𝔞`. -/
theorem exists_mul_expUnit_eq_of_forall_commute_star_mul_self (hstar : ∀ g ∈ G, star g ∈ G)
    (hexp : ∀ x : Matrix m m ℝ, IsSelfAdjoint x → TauCeti.expUnit x ∈ G →
      ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G) {z : GL m ℝ} (hz : z ∈ G)
    (hzz : ∀ H ∈ 𝔞, Commute (star (z : Matrix m m ℝ) * z) H) :
    ∃ k ∈ G ⊓ unitarySubgroup (GL m ℝ), ∃ X ∈ 𝔞, k * TauCeti.expUnit X = z := by
  -- In the polar decomposition `z = k * exp X`, `zᵀ * z = exp (2 X)`, so `X` commutes with `𝔞`.
  obtain ⟨⟨k, X⟩, ⟨hk, hXl, hXs, hzk⟩, -⟩ := existsUnique_mul_expUnit_of_star_mem hstar hexp hz
  dsimp only at hk hXl hXs hzk
  have hXh : X.IsHermitian := isHermitian_iff_isSymm.2 hXs
  have h1 : star (z : Matrix m m ℝ) * z = NormedSpace.exp ((2 : ℝ) • X) := by
    have hu : star (k : Matrix m m ℝ) * k = 1 :=
      mem_unitaryGroup_iff'.1 (TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 hk.2)
    rw [hzk, Units.val_mul, TauCeti.expUnit_coe, star_mul, (hXh.exp.isSelfAdjoint).star_eq,
      mul_assoc, ← mul_assoc (star _), hu, one_mul, two_smul,
      NormedSpace.exp_add_of_commute (Commute.refl _)]
  have h2 : ((2 : ℝ) • X).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, star_trivial, hXh.eq]
  have hXH (H) (hH : H ∈ 𝔞) : Commute X H := by
    have h3 := h2.commute_exp_iff.1 (h1 ▸ (hzz H hH).symm)
    simpa using (h3.smul_right (2⁻¹ : ℝ)).symm
  exact ⟨k, hk, X, h𝔞.mem_of_forall_commute _ hXl hXs hXH, hzk.symm⟩

/-- **The centralizer of `𝔞` in `G` is `M * exp 𝔞`**: for a subgroup `G` of `GL m ℝ` stable under
transposition and containing the line `t ↦ exp (t x)` through every symmetric `x` with `exp x ∈ G`
(which holds when `G` is closed with finitely many connected components,
`Subgroup.expUnit_smul_mem_of_isClosed`), and a maximal abelian subspace `𝔞` of the symmetric part
of its Lie algebra, an element of `G` commutes with `𝔞` if and only if it is `k * exp H` with
`k ∈ M = G.orthogonalCentralizer 𝔞` and `H ∈ 𝔞`. -/
theorem exists_mul_expUnit_eq_iff_forall_commute (hstar : ∀ g ∈ G, star g ∈ G)
    (hexp : ∀ x : Matrix m m ℝ, IsSelfAdjoint x → TauCeti.expUnit x ∈ G →
      ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G) {z : GL m ℝ} (hz : z ∈ G) :
    (∃ k ∈ G.orthogonalCentralizer 𝔞, ∃ H ∈ 𝔞, k * TauCeti.expUnit H = z) ↔
      ∀ H ∈ 𝔞, Commute (z : Matrix m m ℝ) H := by
  refine ⟨?_, fun hzH ↦ ?_⟩
  · rintro ⟨k, hk, H, hH, rfl⟩ H' hH'
    exact h𝔞.commute_mul_expUnit hk hH hH'
  -- `z` commutes with `𝔞`, hence so does `zᵀ * z`; the orthogonal polar factor `k` of `z` lies in
  -- `M`, as `k = z * exp (-X)` with `X ∈ 𝔞`.
  have hzHs (H) (hH : H ∈ 𝔞) : Commute (star (z : Matrix m m ℝ)) H := by
    have := (hzH H hH).star_star
    rwa [(h𝔞.isSelfAdjoint hH).star_eq] at this
  obtain ⟨k, hk, X, hX, hzk⟩ := h𝔞.exists_mul_expUnit_eq_of_forall_commute_star_mul_self hstar
    hexp hz fun H hH ↦ (hzHs H hH).mul_left (hzH H hH)
  refine ⟨k, mem_orthogonalCentralizer.2 ⟨(mem_inf.1 hk).1, (mem_inf.1 hk).2, fun H hH ↦ ?_⟩,
    X, hX, hzk⟩
  have h1 : (k : Matrix m m ℝ) = z * NormedSpace.exp (-X) := by
    rw [← hzk, Units.val_mul, TauCeti.expUnit_coe, mul_assoc, Matrix.exp_mul_exp_neg, mul_one]
  rw [h1]
  exact (hzH H hH).mul_left (h𝔞.commute X hX H hH).neg_left.exp_left

/-- **`P` contains the centralizer of `𝔞` in `G`**: under the hypotheses of
`Subgroup.IsMaximalAbelianSymmetric.exists_mul_expUnit_eq_iff_forall_commute`, every element of `G`
commuting with `𝔞` lies in `G.minimalParabolic 𝔞 H₀`, for every `H₀`. -/
theorem mem_minimalParabolic_of_forall_commute (hstar : ∀ g ∈ G, star g ∈ G)
    (hexp : ∀ x : Matrix m m ℝ, IsSelfAdjoint x → TauCeti.expUnit x ∈ G →
      ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G) {z : GL m ℝ} (hz : z ∈ G)
    (hzH : ∀ H ∈ 𝔞, Commute (z : Matrix m m ℝ) H) :
    z ∈ G.minimalParabolic 𝔞 H₀ := by
  obtain ⟨k, hk, H, hH, rfl⟩ :=
    (h𝔞.exists_mul_expUnit_eq_iff_forall_commute hstar hexp hz).2 hzH
  exact mul_mem (orthogonalCentralizer_le_minimalParabolic G 𝔞 H₀ hk)
    (expUnit_mem_minimalParabolic hH)

/-- **`P` contains the centre of `G`**: under the hypotheses of
`Subgroup.IsMaximalAbelianSymmetric.mem_minimalParabolic_of_forall_commute`, every element of `G`
in the centralizer of `G` lies in `G.minimalParabolic 𝔞 H₀`, for every `H₀`. -/
theorem mem_minimalParabolic_of_mem_centralizer (hstar : ∀ g ∈ G, star g ∈ G)
    (hexp : ∀ x : Matrix m m ℝ, IsSelfAdjoint x → TauCeti.expUnit x ∈ G →
      ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G) {z : GL m ℝ} (hz : z ∈ G)
    (hzc : z ∈ centralizer (G : Set (GL m ℝ))) : z ∈ G.minimalParabolic 𝔞 H₀ :=
  h𝔞.mem_minimalParabolic_of_forall_commute hstar hexp hz fun H hH ↦
    (h𝔞.isHermitian hH).commute_exp_iff.1 <| by
      rw [← TauCeti.expUnit_coe]
      exact congrArg Units.val (mem_centralizer_iff.1 hzc _ (h𝔞.expUnit_mem hH)).symm

end IsMaximalAbelianSymmetric

end Subgroup
