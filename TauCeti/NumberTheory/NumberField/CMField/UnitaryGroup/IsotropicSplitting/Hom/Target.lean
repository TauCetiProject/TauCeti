/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Kronecker.Target
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.AdelicVectors
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.ParabolicAction

/-!
# The splitting of maps into a split framed hermitian space

For a splitting `D` of `V` over `V₀` and a framed hermitian space `T`, the induced splitting
`TauCeti.IsotropicSplitting.homTarget` of `Hom(T, V)` has core `Hom(T, V₀)`. In matrices its
frames are `Z ↦ k Z J_T` and `Z ↦ l Z`, and its core embedding sends `Y` to `ι Y`.

At the infinite and finite places the frame of the space of maps is `x_V ⊗ (x_T⁻¹)ᵀ`.
Reading the first frame through its inverse introduces the factor `J_T x_T` on the right,
and reading the opposite frame introduces `x_T`. In the core embedding the two source
frames cancel. These are the frames for the target side of the mixed model in
`New.Space.Splitting.homTarget` in
[grh-lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/DualPair/MixedModel.lean)
(Apache 2.0, Copyright 2026 Anthropic, PBC).

## Main results

* `TauCeti.IsotropicSplitting.homTarget_kVec`, `TauCeti.IsotropicSplitting.homTarget_lVec`,
  `TauCeti.IsotropicSplitting.homTarget_coreVec`: the adelic vectors of the induced splitting of
  `Hom(T, V)`, read as adelic `n × n′` matrices (`TauCeti.adelicUncurry`) when the frames of `V`
  and `T` are indexed by `n` and `n′`, are the maps `x⁻¹ k Z J_T x_T`, `x⁻¹ l Z x_T` and
  `x⁻¹ ι x₀ W`.
* `TauCeti.IsotropicSplitting.exists_onHom_smul_homTarget_kVec`,
  `TauCeti.IsotropicSplitting.exists_onHom_smul_homTarget_coreVec`: if `g` acts on the
  `k`-vectors of `D` by `m` and on the core vectors by `g₀` modulo `k`-vectors, then `(h, g)` maps
  the frame `k` of the induced splitting of `Hom(T, V)` to `k M` with
  `det M = (det m)^{|n′|} (det h)^{−|p|}`, and acts on its core vectors by `(h, g₀)` modulo
  `k`-vectors.
* `TauCeti.IsotropicSplitting.onHom_adelicLevi_smul_homTarget_lVec`: for a second splitting `X`
  of the target, the Levi elements `(m_D(u, g), m_X(v, h))` map the vector of the frame `l` of the
  induced splitting at `v* Z (u⁻¹)* lCoord_D` to its vector at `Z lCoord_D`.

## References

The adelic vectors and the action of the pair are ported from
`New.Space.Splitting.homTarget_kAdelic`, `New.Space.Splitting.homTarget_iAdelic` and the action
computations in the proof of `New.Space.Splitting.homTarget_zeroTerm_pairWeil` in
`src/Lib/Weil/DualPair/MixedModel.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). The vector of the frame `l`,
`TauCeti.IsotropicSplitting.homTarget_lVec`, is computed in the same way; it supplies the
translations in the dual terms along a line of `New.Exchange.lineTerm` in
`src/Lib/SiegelWeil/Tower/LineTerms.lean` of that repository. The action of Levi elements on
these vectors, `TauCeti.IsotropicSplitting.onHom_adelicLevi_smul_homTarget_lVec`, is adapted
from `New.Exchange.lineLevi_inv_mul_lAdelic_mul_levi` in the same file.
-/

public section

noncomputable section

open Matrix NumberField
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p m : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀]
  [Fintype p] [DecidableEq p] [Fintype m] [DecidableEq m]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {t : m → ℤˣ}
  {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p) (T : FramedHermitianSpace E t)

/-- The splitting of `Hom(T, V)` over `Hom(T, V₀)` induced by a splitting of the target.
Its slice indices are matrices with one row per isotropic direction and one column per
source coordinate. -/
def homTarget : IsotropicSplitting (T.hom V).gram (T.hom V₀).gram (p × m) :=
  (D.kroneckerTarget T.isHermitian_gram T.isUnit_gram).copy (T.gram_hom V) (T.gram_hom V₀)

/-- The first frame of the induced splitting uses the Gram matrix of `T` on the right. -/
@[simp] theorem homTarget_k : (D.homTarget T).k = D.k ⊗ₖ T.gramᵀ := by
  rw [homTarget, copy_k, kroneckerTarget_k]

/-- The opposite frame of the induced splitting acts on each column by `D.l`. -/
@[simp] theorem homTarget_l : (D.homTarget T).l = D.l ⊗ₖ 1 := by
  rw [homTarget, copy_l, kroneckerTarget_l]

/-- The induced core embedding acts on each column by `D.ι`. -/
@[simp] theorem homTarget_ι : (D.homTarget T).ι = D.ι ⊗ₖ 1 := by
  rw [homTarget, copy_ι, kroneckerTarget_ι]

/-- The first coordinate multiplies the projected matrix on the right by `T.gram⁻¹`. -/
@[simp] theorem homTarget_kCoord : (D.homTarget T).kCoord = D.kCoord ⊗ₖ T.gram⁻¹ᵀ := by
  rw [homTarget, copy_kCoord, kroneckerTarget_kCoord]

/-- The opposite coordinate reads the slice index column by column. -/
@[simp] theorem homTarget_lCoord : (D.homTarget T).lCoord = D.lCoord ⊗ₖ 1 := by
  rw [homTarget, copy_lCoord, kroneckerTarget_lCoord]

/-- The core projection projects each column onto the core of `V`. -/
@[simp] theorem homTarget_ιCoord : (D.homTarget T).ιCoord = D.ιCoord ⊗ₖ 1 := by
  rw [homTarget, copy_ιCoord, kroneckerTarget_ιCoord]

-- The general adelic-frame rules already simplify these projections. The explicit formulas
-- below expose their Kronecker factors for rewrites before expanding the frames.
/-- The first frame at the infinite places, with the factor `J_T x_T` on the right. -/
theorem homTarget_infiniteSplitting_k :
    (D.homTarget T).infiniteSplitting.k = D.infiniteSplitting.k ⊗ₖ
      (T.gram.map (algebraMap E (InfiniteAdeleRing E)) * (T.frame.1 : Matrix m m _))ᵀ := by
  rw [infiniteSplitting_k, homTarget_k, ← GeneralLinearGroup.coe_inv (T.hom V).frame.1,
    T.coe_inv_frame_fst_hom, GeneralLinearGroup.coe_inv V.frame.1,
    kronecker_transpose_mul_map_kronecker, transpose_transpose, infiniteSplitting_k]

/-- The first frame at the finite places, with the factor `J_T x_T` on the right. -/
theorem homTarget_finiteSplitting_k :
    (D.homTarget T).finiteSplitting.k = D.finiteSplitting.k ⊗ₖ
      (T.gram.map (algebraMap E 𝔸ᶠ[E]) * (T.frame.2 : Matrix m m _))ᵀ := by
  rw [finiteSplitting_k, homTarget_k, ← GeneralLinearGroup.coe_inv (T.hom V).frame.2,
    T.coe_inv_frame_snd_hom, GeneralLinearGroup.coe_inv V.frame.2,
    kronecker_transpose_mul_map_kronecker, transpose_transpose, finiteSplitting_k]

/-- The opposite frame at the infinite places lifts a slice index `Z` to `l_∞ Z x_{T,∞}`. -/
theorem homTarget_infiniteSplitting_l :
    (D.homTarget T).infiniteSplitting.l =
      D.infiniteSplitting.l ⊗ₖ (T.frame.1 : Matrix m m (InfiniteAdeleRing E))ᵀ := by
  rw [infiniteSplitting_l, homTarget_l, ← GeneralLinearGroup.coe_inv (T.hom V).frame.1,
    T.coe_inv_frame_fst_hom, GeneralLinearGroup.coe_inv V.frame.1,
    kronecker_transpose_mul_map_kronecker, transpose_one, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.one_mul, infiniteSplitting_l]

/-- The opposite frame at the finite places lifts a slice index `Z` to `l_f Z x_{T,f}`. -/
theorem homTarget_finiteSplitting_l :
    (D.homTarget T).finiteSplitting.l =
      D.finiteSplitting.l ⊗ₖ (T.frame.2 : Matrix m m 𝔸ᶠ[E])ᵀ := by
  rw [finiteSplitting_l, homTarget_l, ← GeneralLinearGroup.coe_inv (T.hom V).frame.2,
    T.coe_inv_frame_snd_hom, GeneralLinearGroup.coe_inv V.frame.2,
    kronecker_transpose_mul_map_kronecker, transpose_one, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.one_mul, finiteSplitting_l]

/-- At the infinite places the core embedding acts on columns by the core embedding of `D`. -/
theorem homTarget_infiniteSplitting_ι :
    (D.homTarget T).infiniteSplitting.ι = D.infiniteSplitting.ι ⊗ₖ 1 := by
  rw [infiniteSplitting_ι, homTarget_ι, ← GeneralLinearGroup.coe_inv (T.hom V).frame.1,
    T.coe_inv_frame_fst_hom, GeneralLinearGroup.coe_inv V.frame.1,
    T.coe_frame_fst_hom,
    GeneralLinearGroup.kronecker_transpose_mul_map_kronecker_one_mul_inv_transpose,
    infiniteSplitting_ι]

/-- At the finite places the core embedding acts on columns by the core embedding of `D`. -/
theorem homTarget_finiteSplitting_ι :
    (D.homTarget T).finiteSplitting.ι = D.finiteSplitting.ι ⊗ₖ 1 := by
  rw [finiteSplitting_ι, homTarget_ι, ← GeneralLinearGroup.coe_inv (T.hom V).frame.2,
    T.coe_inv_frame_snd_hom, GeneralLinearGroup.coe_inv V.frame.2,
    T.coe_frame_snd_hom,
    GeneralLinearGroup.kronecker_transpose_mul_map_kronecker_one_mul_inv_transpose,
    finiteSplitting_ι]

end TauCeti.IsotropicSplitting

namespace TauCeti.IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  (T : FramedHermitianSpace E s')

/-! ### The adelic vectors of `Hom(T, V)` and the action of the pair on them -/

/-- The vector `x⁻¹ k b` of the induced splitting of `Hom(T, V)` at `b = Z` is the map
`x⁻¹ k Z J_T x_T`. -/
theorem homTarget_kVec (Z : Matrix p n' (InfiniteAdeleRing E) × Matrix p n' 𝔸ᶠ[E]) :
    (D.homTarget T).kVec (adelicUncurry E p n' Z) =
      adelicUncurry E n n'
        (D.infiniteSplitting.k * Z.1 * (T.gram.map (algebraMap E _) * (T.frame.1 : Matrix n' n' _)),
          D.finiteSplitting.k * Z.2 *
            (T.gram.map (algebraMap E _) * (T.frame.2 : Matrix n' n' _))) := by
  rw [kVec_apply, ← Prod.adelicMulVec_apply ((D.homTarget T).infiniteSplitting.k,
      (D.homTarget T).finiteSplitting.k), homTarget_infiniteSplitting_k,
    homTarget_finiteSplitting_k, adelicMulVec_kronecker_adelicUncurry, transpose_transpose,
    transpose_transpose]

/-- The vector `x⁻¹ l a` of the induced splitting of `Hom(T, V)` at `a = Z` is the map
`x⁻¹ l Z x_T`. -/
theorem homTarget_lVec (Z : Matrix p n' (InfiniteAdeleRing E) × Matrix p n' 𝔸ᶠ[E]) :
    (D.homTarget T).lVec (adelicUncurry E p n' Z) =
      adelicUncurry E n n' (D.infiniteSplitting.l * Z.1 * (T.frame.1 : Matrix n' n' _),
        D.finiteSplitting.l * Z.2 * (T.frame.2 : Matrix n' n' _)) := by
  rw [lVec_apply, ← Prod.adelicMulVec_apply ((D.homTarget T).infiniteSplitting.l,
      (D.homTarget T).finiteSplitting.l), homTarget_infiniteSplitting_l,
    homTarget_finiteSplitting_l, adelicMulVec_kronecker_adelicUncurry, transpose_transpose,
    transpose_transpose]

/-- The vector `x⁻¹ ι x₀ W` of the core of the induced splitting of `Hom(T, V)` is the map
`x⁻¹ ι x₀ W`. -/
theorem homTarget_coreVec (Y : Matrix n₀ n' (InfiniteAdeleRing E) × Matrix n₀ n' 𝔸ᶠ[E]) :
    (D.homTarget T).coreVec (adelicUncurry E n₀ n' Y) =
      adelicUncurry E n n' (D.infiniteSplitting.ι * Y.1, D.finiteSplitting.ι * Y.2) := by
  rw [coreVec_apply, ← Prod.adelicMulVec_apply ((D.homTarget T).infiniteSplitting.ι,
      (D.homTarget T).finiteSplitting.ι), homTarget_infiniteSplitting_ι,
    homTarget_finiteSplitting_ι, adelicMulVec_kronecker_adelicUncurry, transpose_one, transpose_one,
    Matrix.mul_one, Matrix.mul_one]

/-- If `g ∈ G(s)` maps the adelic frame `k` to `k m`, then `x ↦ g x h⁻¹` maps the frame `k` of the
induced splitting of `Hom(T, V)` to `k M` for some `M ∈ GL_{p × n′}(𝔸)` with
`det M = (det m)^{|n′|} (det h)^{−|p|}` in each component: namely
`M = m ⊗ ((J_T x_T) h⁻¹ (J_T x_T)⁻¹)ᵀ`. -/
theorem exists_onHom_smul_homTarget_kVec {g : adelicUnitaryGroup E s}
    {m : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]}
    (hk : ∀ v, g • D.kVec v =
      D.kVec (Prod.adelicMulVec ((m.1 : Matrix p p (InfiniteAdeleRing E)),
        (m.2 : Matrix p p 𝔸ᶠ[E])) v))
    (h : adelicUnitaryGroup E s') :
    ∃ M : GL (p × n') (InfiniteAdeleRing E) × GL (p × n') 𝔸ᶠ[E],
      (∀ u, adelicUnitaryGroup.onHom E s' s (h, g) • (D.homTarget T).kVec u =
        (D.homTarget T).kVec (Prod.adelicMulVec ((M.1 : Matrix (p × n') (p × n') _),
          (M.2 : Matrix (p × n') (p × n') 𝔸ᶠ[E])) u)) ∧
      GeneralLinearGroup.det M.1 = GeneralLinearGroup.det m.1 ^ Fintype.card n' *
        (GeneralLinearGroup.det (h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1)⁻¹ ^
          Fintype.card p ∧
      GeneralLinearGroup.det M.2 = GeneralLinearGroup.det m.2 ^ Fintype.card n' *
        (GeneralLinearGroup.det (h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2)⁻¹ ^
          Fintype.card p := by
  -- The frames `J_T x_T` of `T`, as invertible matrices.
  obtain ⟨c₁, hc₁⟩ := T.isUnit_gram_map_mul_frame_fst
  obtain ⟨c₂, hc₂⟩ := T.isUnit_gram_map_mul_frame_snd
  obtain ⟨hk₁, hk₂⟩ := D.mul_k_of_smul_kVec hk
  simp only [adelicUnitaryGroup.coe_infinitePart, MulEquiv.subgroupCongr_apply,
    adelicUnitaryGroup.coe_finitePart] at hk₁ hk₂
  refine ⟨(GeneralLinearGroup.kroneckerHom (m.1, GeneralLinearGroup.inverseTranspose
        (c₁ * (h : GL n' _ × GL n' 𝔸ᶠ[E]).1 * c₁⁻¹)),
      GeneralLinearGroup.kroneckerHom (m.2, GeneralLinearGroup.inverseTranspose
        (c₂ * (h : GL n' (InfiniteAdeleRing E) × GL n' _).2 * c₂⁻¹))), fun u ↦ ?_, ?_, ?_⟩
  · obtain ⟨Z, rfl⟩ := (adelicUncurry E p n').surjective u
    rw [homTarget_kVec, adelicUnitaryGroup.onHom_smul_adelicUncurry,
      GeneralLinearGroup.coe_kroneckerHom, GeneralLinearGroup.coe_kroneckerHom,
      adelicMulVec_kronecker_adelicUncurry, homTarget_kVec, ← hc₁, ← hc₂]
    congr 1
    simp only [GeneralLinearGroup.coe_inverseTranspose, transpose_transpose, _root_.mul_inv_rev,
      inv_inv, Units.val_mul, ← Matrix.mul_assoc, hk₁, hk₂]
    rw [coe_units_inv c₁, coe_units_inv c₂, nonsing_inv_mul_cancel_right _ _ (isUnits_det_units _),
      nonsing_inv_mul_cancel_right _ _ (isUnits_det_units _)]
  all_goals
    ext1
    simp only [GeneralLinearGroup.val_det_apply, GeneralLinearGroup.coe_kroneckerHom,
      det_kronecker, GeneralLinearGroup.coe_inverseTranspose, det_transpose, _root_.mul_inv_rev,
      inv_inv, ← mul_assoc, ← map_inv, Units.val_mul, det_units_conj, Units.val_pow_eq_pow_val]

/-- If `g ∈ G(s)` acts on the core modulo the adelic frame `k` by `g₀`, that is
`g (x⁻¹ ι x₀ w) = x⁻¹ ι x₀ (g₀ w)` plus a vector of `k`, then `x ↦ g x h⁻¹` acts on the core of the
induced splitting of `Hom(T, V)` modulo its frame `k` by `x ↦ g₀ x h⁻¹`. -/
theorem exists_onHom_smul_homTarget_coreVec {g : adelicUnitaryGroup E s}
    {g₀ : adelicUnitaryGroup E s₀}
    (hcore : ∀ w, ∃ b, g • D.coreVec w = D.coreVec (g₀ • w) + D.kVec b)
    (h : adelicUnitaryGroup E s') (w : (n₀ × n' → InfiniteAdeleRing E) × (n₀ × n' → 𝔸ᶠ[E])) :
    ∃ b, adelicUnitaryGroup.onHom E s' s (h, g) • (D.homTarget T).coreVec w =
      (D.homTarget T).coreVec (adelicUnitaryGroup.onHom E s' s₀ (h, g₀) • w) +
        (D.homTarget T).kVec b := by
  obtain ⟨⟨B₁, hB₁⟩, B₂, hB₂⟩ := D.exists_mul_ι_of_smul_coreVec hcore
  simp only [adelicUnitaryGroup.coe_infinitePart, MulEquiv.subgroupCongr_apply,
    adelicUnitaryGroup.coe_finitePart] at hB₁ hB₂
  -- The frames `J_T x_T` of `T` are invertible.
  have hc₁ := (isUnit_iff_isUnit_det _).mp T.isUnit_gram_map_mul_frame_fst
  have hc₂ := (isUnit_iff_isUnit_det _).mp T.isUnit_gram_map_mul_frame_snd
  obtain ⟨Y, rfl⟩ := (adelicUncurry E n₀ n').surjective w
  refine ⟨adelicUncurry E p n'
    (B₁ * Y.1 *
        (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1⁻¹ : GL n' _) : Matrix n' n' _) *
          (T.gram.map (algebraMap E _) * (T.frame.1 : Matrix n' n' _))⁻¹,
      B₂ * Y.2 *
        (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2⁻¹ : GL n' _) : Matrix n' n' _) *
          (T.gram.map (algebraMap E _) * (T.frame.2 : Matrix n' n' _))⁻¹), ?_⟩
  rw [homTarget_coreVec, adelicUnitaryGroup.onHom_smul_adelicUncurry,
    adelicUnitaryGroup.onHom_smul_adelicUncurry, homTarget_coreVec, homTarget_kVec, ← map_add]
  congr 1
  refine Prod.ext ?_ ?_ <;>
    simp only [Prod.fst_add, Prod.snd_add, ← Matrix.mul_assoc, hB₁, hB₂, Matrix.add_mul,
      nonsing_inv_mul_cancel_right _ _ hc₁, nonsing_inv_mul_cancel_right _ _ hc₂]

section Levi

variable {m m₀ q : Type*} [Fintype m] [DecidableEq m] [Fintype m₀] [DecidableEq m₀] [Fintype q]
  [DecidableEq q] {w : m → ℤˣ} {w₀ : m₀ → ℤˣ} {U : FramedHermitianSpace E w}
  {U₀ : FramedHermitianSpace E w₀} (X : IsotropicSplitting U.gram U₀.gram q)

/-- **Levi elements on the frame `l` of `Hom(V, U)`**: for splittings `D` of `V` along `p` and `X`
of `U` along `q`, the pair `(m_D(u, g), m_X(v, h))`, acting by `x ↦ m_X(v, h) x m_D(u, g)⁻¹`, maps
the vector `x⁻¹ l (v* Z (u⁻¹)* lCoord_D)` of the splitting of `Hom(V, U)` induced by `X` to
`x⁻¹ l (Z lCoord_D)`, for every adelic `q × p` matrix `Z`. -/
theorem onHom_adelicLevi_smul_homTarget_lVec (u : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E])
    (g : adelicUnitaryGroup E s₀) (v : GL q (InfiniteAdeleRing E) × GL q 𝔸ᶠ[E])
    (h : adelicUnitaryGroup E w₀) (Z : Matrix q p (InfiniteAdeleRing E) × Matrix q p 𝔸ᶠ[E]) :
    adelicUnitaryGroup.onHom E s w (D.adelicLevi (u, g), X.adelicLevi (v, h)) •
        (X.homTarget V).lVec (adelicUncurry E q n
          ((v.1 : Matrix q q _)ᴴ * Z.1 * ((u.1⁻¹ : GL p _) : Matrix p p _)ᴴ *
              D.lCoord.map (algebraMap E _),
            (v.2 : Matrix q q _)ᴴ * Z.2 * ((u.2⁻¹ : GL p _) : Matrix p p _)ᴴ *
              D.lCoord.map (algebraMap E _))) =
      (X.homTarget V).lVec (adelicUncurry E q n
        (Z.1 * D.lCoord.map (algebraMap E _), Z.2 * D.lCoord.map (algebraMap E _))) := by
  -- In each component, `m_X(v, h) l_X = l_X (v⁻¹)*` and `lCoord_D x m_D(u, g)⁻¹ = u* lCoord_D x`.
  have hl₁ (Y : Matrix q n (InfiniteAdeleRing E)) :
      ((X.adelicLevi (v, h) : GL m (InfiniteAdeleRing E) × GL m 𝔸ᶠ[E]).1 : Matrix m m _) *
        (X.infiniteSplitting.l * Y) = X.infiniteSplitting.l * ((v.1 : Matrix q q _)⁻¹ᴴ * Y) := by
    rw [← Matrix.mul_assoc, adelicLevi_fst, levi_mul_l, Matrix.mul_assoc]
  have hl₂ (Y : Matrix q n 𝔸ᶠ[E]) :
      ((X.adelicLevi (v, h) : GL m (InfiniteAdeleRing E) × GL m 𝔸ᶠ[E]).2 : Matrix m m _) *
        (X.finiteSplitting.l * Y) = X.finiteSplitting.l * ((v.2 : Matrix q q _)⁻¹ᴴ * Y) := by
    rw [← Matrix.mul_assoc, adelicLevi_snd, levi_mul_l, Matrix.mul_assoc]
  have hc₁ : D.lCoord.map (algebraMap E _) * ((V.frame.1 : Matrix n n (InfiniteAdeleRing E)) *
      (((D.adelicLevi (u, g) : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1⁻¹ : GL n _) :
        Matrix n n _)) =
      (u.1 : Matrix p p _)ᴴ * (D.lCoord.map (algebraMap E _) * (V.frame.1 : Matrix n n _)) := by
    rw [← Matrix.mul_assoc, ← infiniteSplitting_lCoord, adelicLevi_fst,
      D.infiniteSplitting.lCoord_mul_inv_of_mul_k _ u.1
        (D.infiniteSplitting.levi_mul_k (u.1, adelicUnitaryGroup.infinitePart E s₀ g)),
      infiniteSplitting_lCoord]
  have hc₂ : D.lCoord.map (algebraMap E _) * ((V.frame.2 : Matrix n n 𝔸ᶠ[E]) *
      (((D.adelicLevi (u, g) : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2⁻¹ : GL n _) :
        Matrix n n _)) =
      (u.2 : Matrix p p _)ᴴ * (D.lCoord.map (algebraMap E _) * (V.frame.2 : Matrix n n _)) := by
    rw [← Matrix.mul_assoc, ← finiteSplitting_lCoord, adelicLevi_snd,
      D.finiteSplitting.lCoord_mul_inv_of_mul_k _ u.2 (D.finiteSplitting.levi_mul_k
        (u.2, MulEquiv.subgroupCongr unitaryGroupOf_one.symm
          (adelicUnitaryGroup.finitePart E s₀ g))),
      finiteSplitting_lCoord]
  rw [homTarget_lVec, homTarget_lVec, adelicUnitaryGroup.onHom_smul_adelicUncurry]
  congr 1
  -- `(v⁻¹)* v* = 1` and `(u⁻¹)* u* = 1` in each component.
  refine Prod.ext ?_ ?_ <;>
    simp only [Matrix.mul_assoc, hl₁, hl₂, hc₁, hc₂] <;>
    simp only [Matrix.coe_units_inv, conjTranspose_nonsing_inv, det_conjTranspose, isUnit_star,
      isUnits_det_units, nonsing_inv_mul_cancel_left]

end Levi

end TauCeti.IsotropicSplitting
