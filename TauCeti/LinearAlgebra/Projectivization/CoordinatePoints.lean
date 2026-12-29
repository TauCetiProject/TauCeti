/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Monomial
public import TauCeti.LinearAlgebra.Projectivization.MultipleTransitivity
import TauCeti.Data.Fin.Basic
import TauCeti.LinearAlgebra.Projectivization.Action
import TauCeti.LinearAlgebra.Projectivization.Basic

/-!
# The monomial matrices acting on the points `∞` and `0` of the projective line

The monomial matrices in `GL₂(K)`, the products of a diagonal matrix and a permutation matrix,
permute the two coordinate points `∞ = [0 : 1]` and `0 = [1 : 0]` of the projective line. This file
describes the resulting action on the set `{∞, 0}`: it is transitive on points and on ordered pairs
of distinct points, and the stabilizer of every nonempty word is the diagonal torus.

## Main definitions

* `TauCeti.Projectivization.coordinatePoints K`: the set `{∞, 0}`, as a set stable under the
  monomial matrices.
* `TauCeti.Projectivization.coordinatePointsHom K`: the inclusion of `{∞, 0}` in the projective
  line, equivariant along the inclusion of the monomial matrices in `GL₂(K)`.
* `TauCeti.Projectivization.torusMonomialGL K`: the diagonal torus `Kˣ × Kˣ → monomialGL K 2`.

## Main results

* `TauCeti.Projectivization.instIsMultiplyPretransitiveMonomialGLTwo`: the monomial matrices act
  transitively on the ordered pairs of distinct coordinate points.
* `TauCeti.Projectivization.stabilizer_eq_range_torusMonomialGL`: the stabilizer of a nonempty word
  in the coordinate points is the diagonal torus.
-/

public section

open Function MulAction Projectivization
open scoped LinearAlgebra.Projectivization MatrixGroups

namespace TauCeti.Projectivization

variable {K : Type*} [Field K]

/-- Permutation matrices permute the two coordinate points `∞` and `0`. -/
@[simp]
theorem permutationGL_smul_inftyZeroEmbedding (σ : Equiv.Perm (Fin 2)) (c : Fin 2) :
    (permutationGL σ : GL (Fin 2) K) • inftyZeroEmbedding K c = inftyZeroEmbedding K (σ c) := by
  rcases σ.eq_one_or_swap_fin_two with rfl | rfl <;> fin_cases c <;> simp [smul_mk]

/-- A monomial matrix permutes the two coordinate points `∞` and `0`. -/
theorem exists_perm_smul_inftyZeroEmbedding_eq {g : GL (Fin 2) K} (hg : g ∈ monomialGL K 2) :
    ∃ σ : Equiv.Perm (Fin 2), ∀ c, g • inftyZeroEmbedding K c = inftyZeroEmbedding K (σ c) := by
  obtain ⟨d, σ, rfl⟩ := mem_monomialGL_iff.1 hg
  refine ⟨σ, fun c ↦ ?_⟩
  have h : Matrix.GeneralLinearGroup.diagonal d ∈
      stabilizer (GL (Fin 2) K) (inftyZeroEmbedding K) := by
    rw [stabilizer_inftyZeroEmbedding]
    exact mem_diagonalTorus_iff_exists_diagGL.2 ⟨d, rfl⟩
  rw [mul_smul, permutationGL_smul_inftyZeroEmbedding]
  exact DFunLike.congr_fun h (σ c)

/-- A monomial matrix which fixes one of the two coordinate points is diagonal. -/
theorem mem_diagonalTorus_of_smul_inftyZeroEmbedding_eq {g : GL (Fin 2) K}
    (hg : g ∈ monomialGL K 2) {c : Fin 2}
    (h : g • inftyZeroEmbedding K c = inftyZeroEmbedding K c) : g ∈ diagonalTorus K 2 := by
  obtain ⟨σ, hσ⟩ := exists_perm_smul_inftyZeroEmbedding_eq hg
  have hc : σ c = c := (inftyZeroEmbedding K).injective ((hσ c).symm.trans h)
  rw [← stabilizer_inftyZeroEmbedding]
  refine Embedding.ext fun a ↦ (hσ a).trans ?_
  rcases σ.eq_one_or_swap_fin_two with rfl | rfl
  · simp
  · fin_cases c <;> simp at hc

variable (K) in
/-- The set of the two coordinate points `∞ = [0 : 1]` and `0 = [1 : 0]` of the projective line,
which is stable under the monomial matrices. -/
def coordinatePoints : SubMulAction (monomialGL K 2) (ℙ K (Fin 2 → K)) where
  carrier := Set.range (inftyZeroEmbedding K)
  smul_mem' g := by
    rintro _ ⟨c, rfl⟩
    obtain ⟨σ, h⟩ := exists_perm_smul_inftyZeroEmbedding_eq g.property
    exact ⟨σ c, (h c).symm⟩

/-- A point of the projective line is a coordinate point if and only if it is `∞` or `0`. -/
theorem mem_coordinatePoints_iff {x : ℙ K (Fin 2 → K)} :
    x ∈ coordinatePoints K ↔ ∃ c, inftyZeroEmbedding K c = x :=
  Iff.rfl

/-- The entries `∞` and `0` of the pair `(∞, 0)` are coordinate points. -/
@[simp]
theorem inftyZeroEmbedding_mem_coordinatePoints (c : Fin 2) :
    inftyZeroEmbedding K c ∈ coordinatePoints K :=
  ⟨c, rfl⟩

variable (K) in
/-- The inclusion of the points `∞` and `0` in the projective line, equivariant along the inclusion
of the monomial matrices in `GL₂(K)`. -/
def coordinatePointsHom : coordinatePoints K →ₑ[(monomialGL K 2).subtype] ℙ K (Fin 2 → K) where
  toFun := Subtype.val
  map_smul' g x := by
    rw [SubMulAction.val_smul, Subgroup.smul_def, Subgroup.subtype_apply]

-- This cannot be a `simp` lemma: `Subgroup.coe_subtype` rewrites the homomorphism in the type of
-- `coordinatePointsHom K`, after which the left-hand side no longer matches.
/-- The inclusion of the coordinate points sends a coordinate point to itself. -/
theorem coordinatePointsHom_apply (x : coordinatePoints K) : coordinatePointsHom K x = x :=
  (rfl)

/-- The inclusion of the coordinate points in the projective line is injective. -/
theorem coordinatePointsHom_injective : Injective (coordinatePointsHom K) :=
  Subtype.val_injective

variable (K) in
/-- The bijection of `Fin 2` with the coordinate points sending `0` to `∞` and `1` to `0`. -/
noncomputable def equivCoordinatePoints : Fin 2 ≃ coordinatePoints K :=
  Equiv.ofInjective _ (inftyZeroEmbedding K).injective

/-- The coordinate point with index `c` is the entry `c` of the pair `(∞, 0)`. -/
@[simp]
theorem coe_equivCoordinatePoints (c : Fin 2) :
    (equivCoordinatePoints K c : ℙ K (Fin 2 → K)) = inftyZeroEmbedding K c :=
  (rfl)

variable (K) in
/-- There are two coordinate points. -/
@[simp]
theorem natCard_coordinatePoints : Nat.card (coordinatePoints K) = 2 := by
  rw [← Nat.card_congr (equivCoordinatePoints K), Nat.card_fin]

/-- The monomial matrices act transitively on the ordered pairs of distinct coordinate points. -/
instance instIsMultiplyPretransitiveMonomialGLTwo :
    IsMultiplyPretransitive (monomialGL K 2) (coordinatePoints K) 2 :=
  (isPretransitive_iff_base (equivCoordinatePoints K).toEmbedding).2 fun w ↦ by
    let σ : Equiv.Perm (Fin 2) := Equiv.ofBijective (fun c ↦ (equivCoordinatePoints K).symm (w c))
      (Finite.injective_iff_bijective.1 ((Equiv.injective _).comp w.injective))
    refine ⟨permutationMonomialGL K 2 σ, Embedding.ext fun c ↦ Subtype.ext ?_⟩
    have h : (permutationGL σ : GL (Fin 2) K) • inftyZeroEmbedding K c = w c := by
      rw [permutationGL_smul_inftyZeroEmbedding, ← coe_equivCoordinatePoints]
      simp [σ]
    simpa [Subgroup.smul_def] using h

/-- The monomial matrices act transitively on the coordinate points, stated for words with one
letter. -/
instance instIsMultiplyPretransitiveMonomialGLOne :
    IsMultiplyPretransitive (monomialGL K 2) (coordinatePoints K) 1 :=
  is_one_pretransitive_iff.2 isPretransitive_of_is_two_pretransitive

variable (K) in
/-- The diagonal torus `(a, d) ↦ diag(a, d)`, with values in the monomial matrices. -/
def torusMonomialGL : Kˣ × Kˣ →* monomialGL K 2 :=
  ((GL2Borel K).subtype.comp GL2Borel.torusHom).codRestrict _ fun t ↦
    diagonalTorus_le_monomialGL <| stabilizer_inftyZeroEmbedding K ▸
      torusHom_smul_inftyZeroEmbedding t

/-- The underlying matrix is that of the split torus `TauCeti.GL2Borel.torusHom`. -/
@[simp]
theorem coe_torusMonomialGL (t : Kˣ × Kˣ) :
    (torusMonomialGL K t : GL (Fin 2) K) = (GL2Borel.torusHom t : GL2Borel K) :=
  (rfl)

/-- The diagonal torus embeds in the monomial matrices. -/
theorem torusMonomialGL_injective : Injective (torusMonomialGL K) := fun s t h ↦
  LeftInverse.injective GL2Borel.diag_torusHom <| Subtype.ext <| by
    rw [← coe_torusMonomialGL, h, coe_torusMonomialGL]

/-- The image of `Kˣ × Kˣ` in the monomial matrices is the subgroup of diagonal matrices. -/
theorem range_torusMonomialGL :
    (torusMonomialGL K).range = (diagonalTorus K 2).subgroupOf (monomialGL K 2) := by
  ext g
  rw [Subgroup.mem_subgroupOf, ← stabilizer_inftyZeroEmbedding]
  refine ⟨?_, fun hg ↦ ⟨stabilizerInftyZeroEquiv K ⟨g, hg⟩, Subtype.ext ?_⟩⟩
  · rintro ⟨t, rfl⟩
    exact torusHom_smul_inftyZeroEmbedding t
  · rw [coe_torusMonomialGL, ← coe_stabilizerInftyZeroEquiv_symm_apply_eq_torusHom,
      MulEquiv.symm_apply_apply]

/-- **The stabilizer of a nonempty word in the coordinate points is the diagonal torus.** -/
theorem stabilizer_eq_range_torusMonomialGL {n : ℕ} [NeZero n] (w : Fin n ↪ coordinatePoints K) :
    stabilizer (monomialGL K 2) w = (torusMonomialGL K).range := by
  rw [range_torusMonomialGL]
  ext g
  rw [Subgroup.mem_subgroupOf]
  refine ⟨fun h ↦ ?_, fun h ↦ Embedding.ext fun a ↦ Subtype.ext ?_⟩
  · obtain ⟨c, hc⟩ := (w 0).property
    refine mem_diagonalTorus_of_smul_inftyZeroEmbedding_eq g.property (c := c) ?_
    rw [hc]
    exact congrArg Subtype.val (DFunLike.congr_fun h 0)
  · rw [← stabilizer_inftyZeroEmbedding] at h
    obtain ⟨c, hc⟩ := (w a).property
    have hc' : (g : GL (Fin 2) K) • inftyZeroEmbedding K c = inftyZeroEmbedding K c :=
      DFunLike.congr_fun h c
    rwa [hc] at hc'

end TauCeti.Projectivization
