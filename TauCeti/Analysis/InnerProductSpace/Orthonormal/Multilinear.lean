/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Topology.MetricSpace.Holder
import TauCeti.Topology.MetricSpace.Holder
import TauCeti.Analysis.Normed.Module.Multilinear.Basis

/-!
# The norm of a multilinear map on an orthonormal basis

A continuous multilinear map `M` on finite-dimensional inner product spaces is determined by its
values on tuples of vectors of orthonormal bases `b j`, and its operator norm is controlled by
them: `‖M‖ ≤ ∑_r ‖M (fun j => b j (r j))‖`, the sum running over all tuples `r` of basis indices
(`ContinuousMultilinearMap.opNorm_le_sum_norm_apply_orthonormalBasis`). This is the case of the
bound `ContinuousMultilinearMap.opNorm_le_prod_mul_sum_norm_apply_basis` for arbitrary bases in
which the coordinate isomorphisms have norm at most one. For a second derivative, this bounds the
norm of the Hessian by the sum of the absolute values of its matrix entries.
The linear case, `‖L‖ ≤ ∑ i, ‖L (b i)‖`, is
`ContinuousLinearMap.opNorm_le_sum_norm_apply_orthonormalBasis`; for a first derivative it bounds
the norm of the gradient by the sum of the absolute values of the partial derivatives. If `G` also
has an orthonormal basis `c`, then `‖L‖ ≤ ∑ i, ∑ j, ‖⟪c j, L (b i)⟫‖`, the sum of the norms of the
matrix entries (`ContinuousLinearMap.opNorm_le_sum_sum_norm_inner_orthonormalBasis`). The square
form `‖L‖² ≤ ∑ i, ‖L (b i)‖²` of the linear case
(`ContinuousLinearMap.opNorm_sq_le_sum_norm_apply_sq_orthonormalBasis`) bounds the squared operator
norm by the sum of the squared norms of the values on the basis (the squared Hilbert–Schmidt norm
when `G` is an inner product space), and hence the norm of a matrix by its columns in square mean,
`‖L‖² ≤ (card ι) ∑ i, ‖L (b i)‖²`
(`ContinuousLinearMap.opNorm_sq_le_card_mul_sum_norm_apply_sq_orthonormalBasis`). For a bilinear
map `B`, the square form in each slot bounds `‖B v w‖` by `‖v‖ ‖w‖` times the Hilbert–Schmidt norm
`(∑ i, ∑ j, ‖B (b i) (b' j)‖²)^(1/2)`
(`LinearMap.norm_apply_apply_le_mul_mul_sqrt_sum_sum_sq_orthonormalBasis`), and on a vector of an
orthonormal basis a continuous bilinear map is bounded by its norm
(`ContinuousLinearMap.norm_apply_orthonormalBasis_apply_le`).
In the last slot alone: a multilinear map `M` that reads its last argument through the orthogonal
projection onto a subspace `K` is bounded by the sum of the norms of the maps it induces with the
vectors of an orthonormal basis of `K` in that slot
(`ContinuousMultilinearMap.opNorm_le_sum_of_apply_snoc_orthonormalBasis`).

Conversely, the entries `H ![b i, b j]` of a bilinear map on an orthonormal basis are bounded by
the operator norm (`ContinuousMultilinearMap.norm_apply_orthonormalBasis_le`). For a bilinear map
`H` on a space with an orthonormal basis indexed by `ι`, an entry bound `‖H ![b i, b j]‖ ≤ B`
gives `‖H‖ ≤ (card ι)² B` (`ContinuousMultilinearMap.opNorm_le_card_sq_mul_of_norm_apply_le`).
A Hölder family of bilinear maps has Hölder entries with the same constant
(`HolderOnWith.apply_orthonormalBasis`), and conversely a family whose entries are Hölder with
constant `C` is Hölder with constant `(card ι)² C` (`HolderOnWith.of_apply_orthonormalBasis`).
These are the bounds relating a Hessian to its matrix entries.
In every arity, the value of a multilinear map on a tuple of vectors of orthonormal bases is
bounded by its operator norm (`ContinuousMultilinearMap.norm_apply_orthonormalBasis_le_opNorm`), a
Hölder family of multilinear maps has Hölder values on each such tuple
(`HolderWith.apply_orthonormalBasis`), and conversely a family whose values on the tuples `w` are
Hölder with constants `C w` is Hölder with constant `∑ w, C w`
(`HolderWith.of_apply_orthonormalBasis`).
-/

public section

namespace ContinuousLinearMap

variable {𝕜 E G ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] [Fintype ι]

/-- The operator norm of a continuous linear map on an inner product space is at most the sum of
the norms of its values on the vectors of an orthonormal basis. -/
theorem opNorm_le_sum_norm_apply_orthonormalBasis (L : E →L[𝕜] G) (b : OrthonormalBasis ι 𝕜 E) :
    ‖L‖ ≤ ∑ i, ‖L (b i)‖ := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun x => ?_
  -- Expand the argument in the basis and use linearity.
  conv_lhs => rw [← b.sum_repr x]
  rw [map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, norm_smul, mul_comm]
  gcongr
  exact (PiLp.norm_apply_le (b.repr x) i).trans_eq (b.repr.norm_map x)

/-- The operator norm of a continuous linear map between inner product spaces is at most the sum
of the norms of its matrix entries in orthonormal bases. -/
theorem opNorm_le_sum_sum_norm_inner_orthonormalBasis {F κ : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] [Fintype κ] (L : E →L[𝕜] F) (b : OrthonormalBasis ι 𝕜 E)
    (c : OrthonormalBasis κ 𝕜 F) : ‖L‖ ≤ ∑ i, ∑ j, ‖inner 𝕜 (c j) (L (b i))‖ := by
  refine (L.opNorm_le_sum_norm_apply_orthonormalBasis b).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← innerSL_apply_norm 𝕜]
  refine ((innerSL 𝕜 (L (b i))).opNorm_le_sum_norm_apply_orthonormalBasis c).trans_eq
    (Finset.sum_congr rfl fun j _ => ?_)
  rw [innerSL_apply_apply, norm_inner_symm]

/-- The value of a continuous bilinear map is bounded by the product of the argument norms
times the sum of its norms on pairs of vectors from orthonormal bases. -/
theorem norm_apply_apply_le_mul_mul_sum_sum_norm_orthonormalBasis {F κ : Type*}
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [Fintype κ]
    (B : E →L[𝕜] F →L[𝕜] G) (b : OrthonormalBasis ι 𝕜 E) (c : OrthonormalBasis κ 𝕜 F)
    (v : E) (w : F) : ‖B v w‖ ≤ ‖v‖ * ‖w‖ * ∑ i, ∑ j, ‖B (b i) (c j)‖ := by
  have hB : ‖B‖ ≤ ∑ i, ∑ j, ‖B (b i) (c j)‖ :=
    (B.opNorm_le_sum_norm_apply_orthonormalBasis b).trans
      (Finset.sum_le_sum fun i _ ↦ (B (b i)).opNorm_le_sum_norm_apply_orthonormalBasis c)
  calc
    ‖B v w‖ ≤ (∑ i, ∑ j, ‖B (b i) (c j)‖) * ‖v‖ * ‖w‖ :=
      B.le_of_opNorm₂_le_of_le hB (le_refl ‖v‖) (le_refl ‖w‖)
    _ = _ := by rw [mul_assoc, mul_comm (∑ i, ∑ j, ‖B (b i) (c j)‖)]

/-- The squared operator norm of a continuous linear map on an inner product space is at most the
sum of the squared norms of its values on the vectors of an orthonormal basis. When the codomain
is an inner product space, this sum is the squared Hilbert–Schmidt norm. -/
theorem opNorm_sq_le_sum_norm_apply_sq_orthonormalBasis (L : E →L[𝕜] G)
    (b : OrthonormalBasis ι 𝕜 E) : ‖L‖ ^ 2 ≤ ∑ i, ‖L (b i)‖ ^ 2 := by
  have hS : 0 ≤ ∑ i, ‖L (b i)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h : ‖L‖ ≤ √(∑ i, ‖L (b i)‖ ^ 2) := by
    refine L.opNorm_le_bound (Real.sqrt_nonneg _) fun x => ?_
    -- Expand the argument in the basis and apply the Cauchy–Schwarz inequality to the sum.
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    simp only [map_smul, norm_smul]
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_
    rw [mul_comm, ← b.repr.norm_map x, EuclideanSpace.norm_eq]
  calc ‖L‖ ^ 2 ≤ √(∑ i, ‖L (b i)‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := Real.sq_sqrt hS

/-- The squared operator norm of a continuous linear map on an inner product space is at most the
number of vectors of an orthonormal basis times the sum of the squared norms of its values on
them. It is a weakening of
`ContinuousLinearMap.opNorm_sq_le_sum_norm_apply_sq_orthonormalBasis`. -/
theorem opNorm_sq_le_card_mul_sum_norm_apply_sq_orthonormalBasis (L : E →L[𝕜] G)
    (b : OrthonormalBasis ι 𝕜 E) : ‖L‖ ^ 2 ≤ Fintype.card ι * ∑ i, ‖L (b i)‖ ^ 2 := by
  refine (L.opNorm_sq_le_sum_norm_apply_sq_orthonormalBasis b).trans ?_
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · exact le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (by exact_mod_cast Fintype.card_pos)

/-- On a vector of an orthonormal basis, a bilinear map is bounded by its norm:
`‖L (b i) w‖ ≤ ‖L‖ ‖w‖`. -/
theorem norm_apply_orthonormalBasis_apply_le {G' : Type*} [SeminormedAddCommGroup G']
    [NormedSpace 𝕜 G'] (L : E →L[𝕜] G →L[𝕜] G') (b : OrthonormalBasis ι 𝕜 E) (i : ι) (w : G) :
    ‖L (b i) w‖ ≤ ‖L‖ * ‖w‖ := by
  simpa only [b.orthonormal.1 i, mul_one] using L.le_opNorm₂ (b i) w

end ContinuousLinearMap

namespace LinearMap

variable {𝕜 E E' G ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
  [Fintype ι] [Fintype κ]

/-- **The Hilbert–Schmidt bound for a bilinear map.** For orthonormal bases `b` and `b'`, the value
of a bilinear map `B` at `(v, w)` is at most `‖v‖ ‖w‖` times the Hilbert–Schmidt norm
`(∑ i, ∑ j, ‖B (b i) (b' j)‖²)^(1/2)` of `B` in these bases. -/
theorem norm_apply_apply_le_mul_mul_sqrt_sum_sum_sq_orthonormalBasis
    (B : E →ₗ[𝕜] E' →ₗ[𝕜] G) (b : OrthonormalBasis ι 𝕜 E) (b' : OrthonormalBasis κ 𝕜 E')
    (v : E) (w : E') :
    ‖B v w‖ ≤ ‖v‖ * ‖w‖ * √(∑ i, ∑ j, ‖B (b i) (b' j)‖ ^ 2) := by
  have : FiniteDimensional 𝕜 E := Module.Finite.of_basis b.toBasis
  have : FiniteDimensional 𝕜 E' := Module.Finite.of_basis b'.toBasis
  -- In the second slot, `‖B (b i) w‖² ≤ ‖w‖² ∑ⱼ ‖B (b i) (b' j)‖²`.
  have hi (i : ι) : ‖B (b i) w‖ ^ 2 ≤ ‖w‖ ^ 2 * ∑ j, ‖B (b i) (b' j)‖ ^ 2 := by
    set K := LinearMap.toContinuousLinearMap (B (b i))
    have hK : ‖K‖ ^ 2 ≤ ∑ j, ‖B (b i) (b' j)‖ ^ 2 := by
      simpa [K] using K.opNorm_sq_le_sum_norm_apply_sq_orthonormalBasis b'
    calc ‖B (b i) w‖ ^ 2 = ‖K w‖ ^ 2 := by simp [K]
      _ ≤ (‖K‖ * ‖w‖) ^ 2 := by gcongr; exact K.le_opNorm w
      _ = ‖w‖ ^ 2 * ‖K‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  -- In the first slot, `‖B v w‖ ≤ ‖v‖ (∑ᵢ ‖B (b i) w‖²)^(1/2)`.
  set L := LinearMap.toContinuousLinearMap (B.flip w)
  have hL : ‖L‖ ^ 2 ≤ ∑ i, ‖B (b i) w‖ ^ 2 := by
    simpa [L] using L.opNorm_sq_le_sum_norm_apply_sq_orthonormalBasis b
  replace hL : ‖L‖ ^ 2 ≤ ‖w‖ ^ 2 * ∑ i, ∑ j, ‖B (b i) (b' j)‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact hL.trans (Finset.sum_le_sum fun i _ ↦ hi i)
  calc ‖B v w‖ = ‖L v‖ := by simp [L]
    _ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
    _ ≤ √(‖w‖ ^ 2 * ∑ i, ∑ j, ‖B (b i) (b' j)‖ ^ 2) * ‖v‖ := by
        gcongr
        exact Real.le_sqrt_of_sq_le hL
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]; ring

end LinearMap

namespace ContinuousMultilinearMap

variable {𝕜 G κ : Type*} {E ι : κ → Type*} [RCLike 𝕜]
  [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace 𝕜 (E j)]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] [∀ j, Fintype (ι j)] [Fintype κ]

open scoped Classical in
/-- The operator norm of a continuous multilinear map on inner product spaces is at most the sum
of the norms of its values on tuples of vectors of orthonormal bases, one for each argument. -/
theorem opNorm_le_sum_norm_apply_orthonormalBasis
    (M : ContinuousMultilinearMap 𝕜 E G) (b : ∀ j, OrthonormalBasis (ι j) 𝕜 (E j)) :
    ‖M‖ ≤ ∑ r : ∀ j, ι j, ‖M fun j => b j (r j)‖ := by
  -- The coordinate isomorphisms of orthonormal bases have norm at most one.
  refine (M.opNorm_le_prod_mul_sum_norm_apply_basis fun j => (b j).toBasis).trans ?_
  simp only [OrthonormalBasis.coe_toBasis]
  refine mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => ?_
  simpa using (PiLp.norm_apply_le ((b j).repr x) i).trans_eq ((b j).repr.norm_map x)

/-- Conversely to `ContinuousMultilinearMap.opNorm_le_sum_norm_apply_orthonormalBasis`, the value
of a continuous multilinear map on a tuple of vectors of orthonormal bases, one for each argument,
has norm at most the operator norm. -/
theorem norm_apply_orthonormalBasis_le_opNorm (M : ContinuousMultilinearMap 𝕜 E G)
    (b : ∀ j, OrthonormalBasis (ι j) 𝕜 (E j)) (r : ∀ j, ι j) :
    ‖M fun j => b j (r j)‖ ≤ ‖M‖ := by
  simpa [(b _).orthonormal.1] using M.le_opNorm fun j => b j (r j)

/-- A continuous multilinear map `M` that reads its last argument through the orthogonal
projection onto a subspace `K`, `M m = M (init m, P_K (m last))`, is bounded by the maps `N i` it
induces with the vectors of an orthonormal basis `b` of `K` in the last slot: if
`M (p, b i) = N i p` for all `i` and `p`, then `‖M‖ ≤ ∑ i, ‖N i‖`. This extends
`ContinuousLinearMap.opNorm_le_sum_norm_apply_orthonormalBasis` to the last slot of a multilinear
map. -/
theorem opNorm_le_sum_of_apply_snoc_orthonormalBasis {F ι : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] [Fintype ι] {n : ℕ}
    (M : ContinuousMultilinearMap 𝕜 (fun _ : Fin (n + 1) ↦ F) G) (K : Submodule 𝕜 F)
    [K.HasOrthogonalProjection] (b : OrthonormalBasis ι 𝕜 K)
    (hM : ∀ m, M m = M (Fin.snoc (Fin.init m) (K.starProjection (m (Fin.last n)))))
    (N : ι → ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ F) G)
    (hN : ∀ i p, M (Fin.snoc p (b i : F)) = N i p) :
    ‖M‖ ≤ ∑ i, ‖N i‖ := by
  refine M.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun m ↦ ?_
  set p := Fin.init m
  set y := m (Fin.last n)
  -- The linear map `z ↦ M (p, z)` on `K`.
  set ℓ : K →L[𝕜] G := (M.toContinuousLinearMap (Fin.snoc p 0) (Fin.last n)).comp K.subtypeL
  have hℓ (z : K) : ℓ z = M (Fin.snoc p (z : F)) := by simp [ℓ, Fin.update_snoc_last]
  have hMm : M m = ℓ (K.orthogonalProjectionOnto y) := by
    rw [hM, hℓ, Submodule.starProjection_apply]
  calc ‖M m‖ ≤ ‖ℓ‖ * ‖y‖ := by
        rw [hMm]
        exact ℓ.le_opNorm_of_le (K.norm_orthogonalProjectionOnto_apply_le y)
    _ ≤ (∑ i, ‖N i‖ * ∏ k, ‖p k‖) * ‖y‖ := by
        gcongr
        refine (ℓ.opNorm_le_sum_norm_apply_orthonormalBasis b).trans
          (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [hℓ, hN]
        exact (N i).le_opNorm p
    _ = (∑ i, ‖N i‖) * ∏ k, ‖m k‖ := by
        rw [Fin.prod_univ_castSucc, ← Finset.sum_mul]
        simp only [p, y, Fin.init]
        ring

end ContinuousMultilinearMap

section HolderMultilinear

variable {𝕜 G κ : Type*} {E ι : κ → Type*} [RCLike 𝕜]
  [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace 𝕜 (E j)]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] [∀ j, Fintype (ι j)] [Fintype κ]
  {X : Type*} [PseudoEMetricSpace X] {H : X → ContinuousMultilinearMap 𝕜 E G} {r : NNReal}

/-- A Hölder family of continuous multilinear maps has values on each tuple of vectors of
orthonormal bases, one for each argument, which are Hölder with the same constant. -/
theorem HolderWith.apply_orthonormalBasis {C : NNReal} (h : HolderWith C r H)
    (b : ∀ j, OrthonormalBasis (ι j) 𝕜 (E j)) (w : ∀ j, ι j) :
    HolderWith C r fun x => H x fun j => b j (w j) := fun x y => by
  refine le_trans ?_ (h x y)
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← sub_apply]
  exact ENNReal.ofReal_le_ofReal ((H x - H y).norm_apply_orthonormalBasis_le_opNorm b w)

/-- A family of continuous multilinear maps whose values on each tuple `w` of vectors of
orthonormal bases, one for each argument, are Hölder with constant `C w` is Hölder with constant
`∑ w, C w`. This is the converse of `HolderWith.apply_orthonormalBasis`. -/
theorem HolderWith.of_apply_orthonormalBasis [DecidableEq κ]
    (b : ∀ j, OrthonormalBasis (ι j) 𝕜 (E j)) {C : (∀ j, ι j) → NNReal}
    (h : ∀ w, HolderWith (C w) r fun x => H x fun j => b j (w j)) :
    HolderWith (∑ w, C w) r H := fun x y => by
  calc edist (H x) (H y)
      ≤ ∑ w : ∀ j, ι j, edist (H x fun j => b j (w j)) (H y fun j => b j (w j)) := by
        simp only [eDist_nnDist]
        rw [← ENNReal.ofNNReal_finsetSum, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_sum]
        simp only [coe_nnDist, dist_eq_norm, ← sub_apply]
        -- The sum in `opNorm_le_sum_norm_apply_orthonormalBasis` uses the classical instance.
        convert (H x - H y).opNorm_le_sum_norm_apply_orthonormalBasis b
    _ ≤ ∑ w : ∀ j, ι j, (C w : ENNReal) * edist x y ^ (r : ℝ) :=
        Finset.sum_le_sum fun w _ => h w x y
    _ = ↑(∑ w, C w) * edist x y ^ (r : ℝ) := by
        rw [← Finset.sum_mul, ENNReal.ofNNReal_finsetSum]

end HolderMultilinear

section Bilinear

variable {𝕜 E G ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] [Fintype ι]

namespace ContinuousMultilinearMap

/-- An entry `H ![b i, b j]` of a bilinear map on an orthonormal basis `b` has norm at most the
operator norm. -/
theorem norm_apply_orthonormalBasis_le (H : ContinuousMultilinearMap 𝕜 (fun _ : Fin 2 => E) G)
    (b : OrthonormalBasis ι 𝕜 E) (i j : ι) : ‖H ![b i, b j]‖ ≤ ‖H‖ := by
  simpa [Fin.prod_univ_two] using H.le_opNorm ![b i, b j]

/-- A bilinear map whose entries `H ![b i, b j]` on an orthonormal basis `b` are bounded by `B`
has operator norm at most `(card ι)² B`. -/
theorem opNorm_le_card_sq_mul_of_norm_apply_le
    (H : ContinuousMultilinearMap 𝕜 (fun _ : Fin 2 => E) G) (b : OrthonormalBasis ι 𝕜 E) {B : ℝ}
    (hB : ∀ i j, ‖H ![b i, b j]‖ ≤ B) : ‖H‖ ≤ (Fintype.card ι : ℝ) ^ 2 * B := by
  classical
  refine (H.opNorm_le_sum_norm_apply_orthonormalBasis fun _ => b).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ B fun r _ => ?_).trans_eq ?_
  · have hr : (fun k => b (r k)) = ![b (r 0), b (r 1)] := by
      ext k : 1
      fin_cases k <;> rfl
    rw [hr]
    exact hB _ _
  · simp [Finset.card_univ, nsmul_eq_mul]

end ContinuousMultilinearMap

/-- A family of bilinear maps which is Hölder on a set has entries `H x ![b i, b j]`, on an
orthonormal basis `b`, which are Hölder there with the same constant. -/
theorem HolderOnWith.apply_orthonormalBasis {X : Type*} [PseudoEMetricSpace X]
    {H : X → ContinuousMultilinearMap 𝕜 (fun _ : Fin 2 => E) G} {C r : NNReal} {s : Set X}
    (h : HolderOnWith C r H s) (b : OrthonormalBasis ι 𝕜 E) (i j : ι) :
    HolderOnWith C r (fun x => H x ![b i, b j]) s := fun x hx y hy => by
  refine le_trans ?_ (h x hx y hy)
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← sub_apply]
  exact ENNReal.ofReal_le_ofReal ((H x - H y).norm_apply_orthonormalBasis_le b i j)

/-- A family of bilinear maps whose entries `H x ![b i, b j]`, on an orthonormal basis `b` indexed
by `ι`, are Hölder on a set with constant `C` is Hölder there with constant `(card ι)² C`. This is
the converse of `HolderOnWith.apply_orthonormalBasis`. -/
theorem HolderOnWith.of_apply_orthonormalBasis {X : Type*} [PseudoMetricSpace X]
    {H : X → ContinuousMultilinearMap 𝕜 (fun _ : Fin 2 => E) G} {C r : NNReal} {s : Set X}
    (b : OrthonormalBasis ι 𝕜 E) (h : ∀ i j, HolderOnWith C r (fun x => H x ![b i, b j]) s) :
    HolderOnWith ((Fintype.card ι : NNReal) ^ 2 * C) r H s := by
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  rw [dist_eq_norm]
  refine ((H x - H y).opNorm_le_card_sq_mul_of_norm_apply_le b
    (B := C * dist x y ^ (r : ℝ)) fun i j => ?_).trans_eq (by push_cast; ring)
  rw [sub_apply, ← dist_eq_norm]
  exact (h i j).dist_le hx hy

end Bilinear
