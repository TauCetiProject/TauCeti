/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.AdelicIwasawa
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.DyadicDiagonal
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.Reduction
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.SchurComplement
import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic

/-!
# Parabolic normal form for a complete isotropic splitting

Let `E` be a CM field containing a primitive fourth and a primitive seventh root of unity, `V` a
hermitian space with an adelic frame of signs `s`, and `D` a complete rational isotropic splitting
of `V` along `p` (splitting `V` over an empty core `V₀` into `p` hyperbolic planes, with isotropic
frame `k`). Let `n(ν)` be the adelic unipotent element `D.adelicUnipotent hj 0 ν` and `a_x` the
adelic Levi element of the dyadic diagonal matrix `diag(2_∞ ^ x i)` for `x : p → ℤ`.

There is a compact set `Ω ⊆ M_p(𝔸) × G(s)` such that for every adelic point `g ∈ G(s)` and every
rational isometry `γ ∈ U(J)(E⁺)` there exist `δ ∈ U(J)(E⁺)`, `x : p → ℤ`, `y ∈ GL_p(E)` and
`ν ∈ M_p(𝔸)` such that:
* `(ν, a_x · n(ν)⁻¹ · δ⁻¹ · g) ∈ Ω` (equivalently `δ⁻¹ g = n(ν) a_x⁻¹ κ` with `(ν, κ) ∈ Ω`);
* `(δ⁻¹ γ) k = k y`, so `δ k` and `γ k` span the same rational Lagrangian.

## Main results

* `TauCeti.IsotropicSplitting.exists_isCompact_parabolic_normal_form`: the parabolic normal form
  for a complete splitting.
* `TauCeti.IsotropicSplitting.exists_ideleNorm_iwasawa_det_le`: let `m ∈ GL_r(𝔸)` be the
  Iwasawa factor of `g · m(δ(x), 1) · κ` for a second splitting `D′`, with `g` in a compact set and
  `κ ∈ K_max`. Then `√|det m|_𝔸 / (2^{d_∞})^{∑ u_i}` is bounded, uniformly in `g`, `κ`, `m` and
  `x, u : p → ℕ` for which `δ(x)` and `δ(u)` have the same product with `Z g_∞ k_∞`, where `Z` is
  an archimedean left inverse of the frame of `D′` and `d_∞` is the number of infinite places.

## Method

Given `g` and `γ`, the Iwasawa decomposition
(`TauCeti.IsotropicSplitting.exists_mem_maxCompact_mul_eq_adelicUnipotent_mul_adelicLevi`) writes
`γ⁻¹ g κ = n(0, z) m(a, 1)` with `κ ∈ K_max` (the core being empty). Reduction theory for `GL_p(𝔸)`
(`Matrix.GeneralLinearGroup.exists_isCompact_forall_exists_inv_mul_map_mul_inv_diagGL_mem`)
supplies `x : p → ℤ` and `y ∈ GL_p(E)` with `a⁻¹ y D(x)⁻¹` in a fixed compact set `M`, and
cocompactness of rational matrices in `M_p(𝔸)`
(`TauCeti.GlobalNumberFields.exists_isCompact_forall_exists_add_map_mem`) supplies `r ∈ M_p(E)`
shifting `y⁻¹ z (y⁻¹)ᴴ` into a fixed compact set `N`. Setting `δ = γ (n(0, r) m(y⁻¹, 1))⁻¹` puts
`δ⁻¹ g` into the required normal form while keeping `δ⁻¹ γ k = k y⁻¹`.

For the determinant bound, `(det δ(u))⁻¹ det m` is, in each component, the determinant of a block
matrix that contains `δ(x)` and `δ(u)` only through their inverses
(`TauCeti.IsotropicSplitting.det_fromBlocks_levi_eq`). These have entries in the closed unit box, so
the determinant stays in a compact set of adeles, where the idele norm is bounded.

## Provenance

Adapted from `New.SiegelWeil.exists_compact_parabolic_normal_form` in
`grh/src/Lib/SiegelWeil/Formula/WeilRange.lean` of grh-lean
(https://github.com/lsernau/grh-lean, revision `72fead1`, Apache 2.0, Copyright 2026 Anthropic,
PBC), where the adele ring is a single ring and the compact set `N` comes from a covolume-one
lattice; here the archimedean and finite components are tracked separately and `N` comes from
cocompactness of `M_p(E)` in `M_p(𝔸)`.

`TauCeti.IsotropicSplitting.exists_ideleNorm_iwasawa_det_le` is adapted from the Schur-complement
determinant bound inside `New.SiegelWeil.exists_zeroTerm_normalisedTorus_le` in
`grh/src/Lib/SiegelWeil/Formula/LagrangianZeroTerms.lean` of the same repository (commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti.IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)

/-! ### Parabolic normal form for a complete splitting -/

/-- Algebraic reduction step: left-multiplying a core-trivial Iwasawa factor `n(0, z) m(a, 1) κ⁻¹`
by the rational parabolic element `δ₀ = n(0, r) m(y⁻¹, 1)`. -/
private theorem rationalEmbedding_parabolic_mul_eq {j : Eˣ} (hj : star (j : E) = -j)
    {g κ : adelicUnitaryGroup E s} {γ : unitaryGroupOf V.gram}
    {a : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]}
    {z : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]}
    (h_iwa : (V.rationalEmbedding γ)⁻¹ * g * κ = D.adelicUnipotent hj 0 z * D.adelicLevi (a, 1))
    {y : GL p E} {r : Matrix p p E}
    (yA : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E])
    (ν : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    (hyA : yA = (GeneralLinearGroup.map (algebraMap E _) y⁻¹,
      GeneralLinearGroup.map (algebraMap E _) y⁻¹))
    (hν : ν = ((yA.1 : Matrix p p _) * z.1 * (yA.1 : Matrix p p _)ᴴ + r.map (algebraMap E _),
      (yA.2 : Matrix p p _) * z.2 * (yA.2 : Matrix p p _)ᴴ + r.map (algebraMap E _))) :
    V.rationalEmbedding (γ * (D.unipotent hj 0 r * D.levi (y⁻¹, 1))⁻¹)⁻¹ * g =
      D.adelicUnipotent hj 0 ν * D.adelicLevi (yA * a, 1) * κ⁻¹ := by
  let δ₀ : unitaryGroupOf V.gram := D.unipotent hj 0 r * D.levi (y⁻¹, 1)
  let w : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E] :=
    ((yA.1 : Matrix p p _) * z.1 * (yA.1 : Matrix p p _)ᴴ,
      (yA.2 : Matrix p p _) * z.2 * (yA.2 : Matrix p p _)ᴴ)
  have h_eq : (V.rationalEmbedding γ)⁻¹ * g =
      D.adelicUnipotent hj 0 z * D.adelicLevi (a, 1) * κ⁻¹ :=
    eq_mul_inv_of_mul_eq h_iwa
  have hδ₀ : V.rationalEmbedding δ₀ =
      D.adelicUnipotent hj 0 (r.map (algebraMap E _), r.map (algebraMap E _)) *
        D.adelicLevi (yA, 1) := by
    have hu := D.adelicUnipotent_eq_rationalEmbedding hj (0 : Matrix n₀ p E) r
    simp only [Matrix.map_zero _ (map_zero _), Matrix.mul_zero, Prod.mk_zero_zero] at hu
    rw [hyA, map_mul, ← hu, ← D.adelicLevi_eq_rationalEmbedding y⁻¹ 1, map_one]
  have hconj : D.adelicLevi (yA, 1) * D.adelicUnipotent hj 0 z =
      D.adelicUnipotent hj 0 w * D.adelicLevi (yA, 1) := by
    have h := D.adelicLevi_mul_adelicUnipotent_mul_inv_adelicLevi hj (yA, 1) 0 z
    simp only [Prod.fst_zero, Prod.snd_zero, Matrix.mul_zero, Matrix.zero_mul,
      Prod.mk_zero_zero] at h
    exact mul_inv_eq_iff_eq_mul.mp h
  have hadd : D.adelicUnipotent hj 0 (r.map (algebraMap E _), r.map (algebraMap E _)) *
      D.adelicUnipotent hj 0 w = D.adelicUnipotent hj 0 ν := by
    rw [D.adelicUnipotent_mul_adelicUnipotent]
    congr 1
    · exact add_zero 0
    · refine Prod.ext ?_ ?_ <;> simp [hν, w, add_comm]
  calc V.rationalEmbedding (γ * δ₀⁻¹)⁻¹ * g
    _ = V.rationalEmbedding δ₀ * ((V.rationalEmbedding γ)⁻¹ * g) := by
        simp [_root_.mul_inv_rev, map_mul, map_inv, mul_assoc]
    _ = D.adelicUnipotent hj 0 (r.map (algebraMap E _), r.map (algebraMap E _)) *
          (D.adelicLevi (yA, 1) * D.adelicUnipotent hj 0 z) *
          D.adelicLevi (a, 1) * κ⁻¹ := by
        rw [hδ₀, h_eq]; group
    _ = D.adelicUnipotent hj 0 ν * D.adelicLevi (yA * a, 1) * κ⁻¹ := by
        rw [hconj, ← mul_assoc, hadd, mul_assoc (D.adelicUnipotent hj 0 ν),
          ← map_mul, Prod.mk_mul_mk, one_mul]

/-- **Parabolic normal form for a complete isotropic splitting.** Let `E` contain a primitive fourth
and a primitive seventh root of unity, let `D` be a complete rational isotropic splitting of `V`
along `p` (empty core `n₀`), and let `j` be a unit of `E` with `star j = -j`. There is a compact
set `Ω ⊆ M_p(𝔸) × G(s)` such that for every `g ∈ G(s)` and every rational isometry `γ ∈ U(J)(E⁺)`
there exist `δ ∈ U(J)(E⁺)`, `x : p → ℤ`, `y ∈ GL_p(E)` and `ν ∈ M_p(𝔸)` with
`(ν, a_x · n(0, ν)⁻¹ · δ⁻¹ · g) ∈ Ω` and `(δ⁻¹ γ) k = k y`, where `a_x = m(δ_x, 1)` and
`δ_x = diag(2_∞ ^ x i)` is the dyadic diagonal (`TauCeti.dyadicDiagonal`). -/
theorem exists_isCompact_parabolic_normal_form [IsEmpty n₀] {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) {j : Eˣ} (hj : star (j : E) = -j) :
    ∃ Ω : Set ((Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) × adelicUnitaryGroup E s),
      IsCompact Ω ∧
      ∀ (g : adelicUnitaryGroup E s) (γ : unitaryGroupOf V.gram),
        ∃ (δ : unitaryGroupOf V.gram) (x : p → ℤ) (y : GL p E)
          (ν : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]),
          (ν, D.adelicLevi (dyadicDiagonal E x, 1) * (D.adelicUnipotent hj 0 ν)⁻¹ *
              V.rationalEmbedding δ⁻¹ * g) ∈ Ω ∧
          (((δ⁻¹ * γ : unitaryGroupOf V.gram) : GL n E) : Matrix n n E) * D.k =
            D.k * (y : Matrix p p E) := by
  -- Compact covering sets for the additive shift `N` and `GL_p(𝔸)` reduction `M`
  obtain ⟨N, hN, hN_cover⟩ := GlobalNumberFields.exists_isCompact_forall_exists_add_map_mem E p p
  obtain ⟨M, _, hM, hM_red⟩ :=
    GeneralLinearGroup.exists_isCompact_forall_exists_inv_mul_map_mul_inv_diagGL_mem
      (K := E) (ι := p)
  let e := GeneralLinearGroup.prodEquiv p (InfiniteAdeleRing E) 𝔸ᶠ[E]
  let leviM : GL p 𝔸[E] → adelicUnitaryGroup E s := fun m ↦ D.adelicLevi (e m, 1)
  refine ⟨N ×ˢ ((adelicUnitaryGroup.maxCompact E s : Set (adelicUnitaryGroup E s)) * leviM '' M)⁻¹,
    hN.prod ((adelicUnitaryGroup.isCompact_maxCompact s).mul
      (hM.image (D.continuous_adelicLevi.comp
        (GeneralLinearGroup.continuous_prodEquiv.prodMk continuous_const)))).inv,
    fun g γ ↦ ?_⟩
  -- Iwasawa decomposition of `γ⁻¹ g`, `GL_p` reduction of `a`, and additive shift of `y⁻¹ z (y⁻¹)ᴴ`
  obtain ⟨κ, hκ, a, -, -, c, z, g₀, h_iwa⟩ :=
    exists_mem_maxCompact_mul_eq_adelicUnipotent_mul_adelicLevi h₄ h₇ D hj (0 : p → ℕ)
      ((V.rationalEmbedding γ)⁻¹ * g)
  obtain rfl : c = 0 := Subsingleton.elim c 0
  obtain rfl : g₀ = 1 := Subsingleton.elim g₀ 1
  let aA : GL p 𝔸[E] := e.symm a
  obtain ⟨x, y, hm, -⟩ := hM_red aA
  let yA : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E] :=
    (GeneralLinearGroup.map (algebraMap E _) y⁻¹, GeneralLinearGroup.map (algebraMap E _) y⁻¹)
  let w := ((yA.1 : Matrix p p _) * z.1 * (yA.1 : Matrix p p _)ᴴ,
    (yA.2 : Matrix p p _) * z.2 * (yA.2 : Matrix p p _)ᴴ)
  obtain ⟨r, hr⟩ := hN_cover w
  let ν := (w.1 + r.map (algebraMap E _), w.2 + r.map (algebraMap E _))
  let δ₀ : unitaryGroupOf V.gram := D.unipotent hj 0 r * D.levi (y⁻¹, 1)
  refine ⟨γ * δ₀⁻¹, x, y⁻¹, ν, ⟨hr, ?_⟩, ?_⟩
  -- Normal-form membership in `(K_max * leviM '' M)⁻¹`
  · set m : GL p 𝔸[E] := aA⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸[E]) y *
      (GeneralLinearGroup.diagonal fun i ↦ GlobalNumberFields.twoInf E ^ x i)⁻¹
    have hlevi : D.adelicLevi (dyadicDiagonal E x, 1) * D.adelicLevi (yA * a, 1) =
        (leviM m)⁻¹ := by
      have hy : e (GeneralLinearGroup.map (algebraMap E 𝔸[E]) y) =
          (GeneralLinearGroup.map (algebraMap E _) y, GeneralLinearGroup.map (algebraMap E _) y) :=
        GeneralLinearGroup.prodEquiv_apply ..
      dsimp only [leviM]
      rw [← map_mul, Prod.mk_mul_mk, one_mul, ← map_inv, Prod.inv_mk, inv_one,
        ← e.apply_symm_apply a]
      simp only [dyadicDiagonal_def, m, yA, aA, e, map_mul, map_inv, hy, _root_.mul_inv_rev,
        inv_inv, Prod.inv_mk, mul_assoc]
    refine Set.mem_inv.mpr ⟨κ, hκ, leviM m, Set.mem_image_of_mem leviM hm, ?_⟩
    refine (inv_eq_iff_eq_inv.mpr ?_).symm
    rw [_root_.mul_inv_rev κ, ← hlevi, mul_assoc _ _ g,
      D.rationalEmbedding_parabolic_mul_eq hj h_iwa yA ν rfl rfl]
    group
  -- Lagrangian preservation: `(δ⁻¹ γ) k = δ₀ k = k y⁻¹`
  · rw [_root_.mul_inv_rev, inv_inv, inv_mul_cancel_right]
    simp only [δ₀, Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc, D.levi_mul_k]
    rw [← Matrix.mul_assoc, D.unipotent_mul_k]

/-- The determinant of the block matrix of `det_fromBlocks_levi_eq`, as a function of `g`, `κ` and
the two blocks `b` and `a` that stand for the inverses of elements of `GL_p`. -/
private def leviBlockDet {R : Type*} [CommRing R] [StarRing R] {n n₀ n₀' p r : Type*} [Fintype n]
    [Fintype n₀] [DecidableEq n₀] [Fintype n₀'] [DecidableEq n₀'] [Fintype p] [DecidableEq p]
    [Fintype r] [DecidableEq r] {A : Matrix n n R} {A₀ : Matrix n₀ n₀ R} {A₀' : Matrix n₀' n₀' R}
    (S : IsotropicSplitting A A₀ p) (S' : IsotropicSplitting A A₀' r) (Z : Matrix r n R)
    (g κ : Matrix n n R) (b a : Matrix p p R) : R :=
  (Matrix.fromBlocks (Z * g * (S.l * aᴴ * S.lCoord + S.ι * S.ιCoord) * κ * S'.k)
    (Z * g * S.k) (-S.kCoord * κ * S'.k) b).det

/-- `leviBlockDet` is continuous in the four matrices. -/
private theorem continuous_leviBlockDet {R : Type*} [CommRing R] [StarRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [ContinuousStar R] {n n₀ n₀' p r : Type*} [Fintype n] [Fintype n₀]
    [DecidableEq n₀] [Fintype n₀'] [DecidableEq n₀'] [Fintype p] [DecidableEq p] [Fintype r]
    [DecidableEq r] {A : Matrix n n R} {A₀ : Matrix n₀ n₀ R} {A₀' : Matrix n₀' n₀' R}
    (S : IsotropicSplitting A A₀ p) (S' : IsotropicSplitting A A₀' r) (Z : Matrix r n R)
    {Y : Type*} [TopologicalSpace Y] {g κ : Y → Matrix n n R} {b a : Y → Matrix p p R}
    (hg : Continuous g) (hκ : Continuous κ) (hb : Continuous b) (ha : Continuous a) :
    Continuous fun y ↦ leviBlockDet S S' Z (g y) (κ y) (b y) (a y) := by
  unfold leviBlockDet
  fun_prop

/-- The archimedean component of `δ(x)⁻¹` is the archimedean part of the inverse of the adelic
matrix `diag(2_∞ ^ x i)`. -/
private theorem coe_inv_dyadicDiagonal_fst {F q : Type*} [Field F] [NumberField F] [Fintype q]
    [DecidableEq q] (x : q → ℤ) :
    (((dyadicDiagonal F x).1⁻¹ : GL q (InfiniteAdeleRing F)) : Matrix q q (InfiniteAdeleRing F)) =
      (((GeneralLinearGroup.diagonal fun i ↦ GlobalNumberFields.twoInf F ^ x i)⁻¹ : GL q 𝔸[F]) :
        Matrix q q 𝔸[F]).map (RingHom.fst _ _) := by
  rw [dyadicDiagonal_def, GeneralLinearGroup.prodEquiv_apply, ← GeneralLinearGroup.map_inv,
    GeneralLinearGroup.val_map_apply]

/-- The finite component of `δ(x)⁻¹` is the finite part of the inverse of the adelic matrix
`diag(2_∞ ^ x i)`. -/
private theorem coe_inv_dyadicDiagonal_snd {F q : Type*} [Field F] [NumberField F] [Fintype q]
    [DecidableEq q] (x : q → ℤ) :
    (((dyadicDiagonal F x).2⁻¹ : GL q 𝔸ᶠ[F]) : Matrix q q 𝔸ᶠ[F]) =
      (((GeneralLinearGroup.diagonal fun i ↦ GlobalNumberFields.twoInf F ^ x i)⁻¹ : GL q 𝔸[F]) :
        Matrix q q 𝔸[F]).map (RingHom.snd _ _) := by
  rw [dyadicDiagonal_def, GeneralLinearGroup.prodEquiv_apply, ← GeneralLinearGroup.map_inv,
    GeneralLinearGroup.val_map_apply]

/-- The compactness behind `exists_ideleNorm_iwasawa_det_le`: under its hypotheses, the idele
`(det δ(u))⁻¹ · det m` lies in a compact set of adeles that depends only on the splittings, `Z` and
`K`. -/
private theorem exists_isCompact_inv_det_mul_det_mem
    {n₀' r : Type*} [Fintype n₀'] [DecidableEq n₀'] [Fintype r] [DecidableEq r]
    {s₀' : n₀' → ℤˣ} {V₀' : FramedHermitianSpace E s₀'}
    (D' : IsotropicSplitting V.gram V₀'.gram r)
    (Z : Matrix r n (InfiniteAdeleRing E)) (hZ : Z * D'.infiniteSplitting.k = 1)
    {K : Set (adelicUnitaryGroup E s)} (hK : IsCompact K) :
    ∃ C : Set 𝔸[E], IsCompact C ∧
      ∀ g ∈ K, ∀ κ ∈ adelicUnitaryGroup.maxCompact E s, ∀ x u : p → ℕ,
      ∀ m : GL r (InfiniteAdeleRing E) × GL r 𝔸ᶠ[E],
      (((g * D.adelicLevi (dyadicDiagonal E fun i ↦ (x i : ℤ), 1) * κ : adelicUnitaryGroup E s) :
          GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 : Matrix n n _) * D'.infiniteSplitting.k =
        D'.infiniteSplitting.k * (m.1 : Matrix r r _) →
      (((g * D.adelicLevi (dyadicDiagonal E fun i ↦ (x i : ℤ), 1) * κ : adelicUnitaryGroup E s) :
          GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 : Matrix n n _) * D'.finiteSplitting.k =
        D'.finiteSplitting.k * (m.2 : Matrix r r _) →
      Z * ((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 : Matrix n n _) *
          D.infiniteSplitting.k * ((dyadicDiagonal E fun i ↦ (x i : ℤ)).1 : Matrix p p _) =
        Z * ((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 : Matrix n n _) *
          D.infiniteSplitting.k * ((dyadicDiagonal E fun i ↦ (u i : ℤ)).1 : Matrix p p _) →
      (((GeneralLinearGroup.det (GeneralLinearGroup.diagonal fun i ↦
          GlobalNumberFields.twoInf E ^ (u i : ℤ)))⁻¹ *
        (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.1) *
          IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.2)) : 𝔸[E]ˣ) : 𝔸[E]) ∈ C := by
  let δ (x : p → ℕ) : GL p 𝔸[E] :=
    GeneralLinearGroup.diagonal fun i ↦ GlobalNumberFields.twoInf E ^ (x i : ℤ)
  let g₁ (g : adelicUnitaryGroup E s) : Matrix n n (InfiniteAdeleRing E) :=
    (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1
  let g₂ (g : adelicUnitaryGroup E s) : Matrix n n 𝔸ᶠ[E] :=
    (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2
  -- Continuous block determinant whose value at `(g, κ, δ(u)⁻¹, δ(x)⁻¹)` is `det(δ(u))⁻¹ det(m)`.
  let blockDet (q : adelicUnitaryGroup E s × adelicUnitaryGroup E s ×
      Matrix p p 𝔸[E] × Matrix p p 𝔸[E]) : 𝔸[E] :=
    (leviBlockDet D.infiniteSplitting D'.infiniteSplitting Z (g₁ q.1) (g₁ q.2.1)
        (q.2.2.1.map (RingHom.fst _ _)) (q.2.2.2.map (RingHom.fst _ _)),
      leviBlockDet D.finiteSplitting D'.finiteSplitting D'.finiteSplitting.kCoord (g₂ q.1)
        (g₂ q.2.1) (q.2.2.1.map (RingHom.snd _ _)) (q.2.2.2.map (RingHom.snd _ _)))
  have hcont : Continuous blockDet := by
    have hg₁ : Continuous g₁ :=
      Units.continuous_val.comp (continuous_fst.comp continuous_subtypeVal)
    have hg₂ : Continuous g₂ :=
      Units.continuous_val.comp (continuous_snd.comp continuous_subtypeVal)
    have hm₁ : Continuous fun M : Matrix p p 𝔸[E] ↦ M.map (RingHom.fst _ _) :=
      continuous_id.matrix_map continuous_fst
    have hm₂ : Continuous fun M : Matrix p p 𝔸[E] ↦ M.map (RingHom.snd _ _) :=
      continuous_id.matrix_map continuous_snd
    exact (continuous_leviBlockDet _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop)).prodMk (continuous_leviBlockDet _ _ _ (by fun_prop) (by fun_prop)
        (by fun_prop) (by fun_prop))
  have hbox := (GlobalNumberFields.isCompact_closedAdeleBox E 1).matrix (m := p) (n := p)
  refine ⟨_, (hK.prod ((adelicUnitaryGroup.isCompact_maxCompact s).prod
    (hbox.prod hbox))).image hcont, fun g hg κ hκ x u m hm₁ hm₂ hu ↦
    ⟨(g, κ, ((δ u)⁻¹ : GL p 𝔸[E]), ((δ x)⁻¹ : GL p 𝔸[E])), ⟨hg, hκ,
      GeneralLinearGroup.coe_inv_diagGL_twoInf_zpow_mem_matrix u,
      GeneralLinearGroup.coe_inv_diagGL_twoInf_zpow_mem_matrix x⟩, Prod.ext ?_ ?_⟩⟩
  · dsimp only [blockDet, g₁, leviBlockDet]
    rw [← coe_inv_dyadicDiagonal_fst, ← coe_inv_dyadicDiagonal_fst,
      det_fromBlocks_levi_eq D.infiniteSplitting D'.infiniteSplitting hZ _ _
      (m := m.1) (by simpa only [Subgroup.coe_mul, Prod.fst_mul, Units.val_mul, D.adelicLevi_fst,
        map_one] using hm₁) hu, dyadicDiagonal_def,
      GeneralLinearGroup.prodEquiv_apply, GeneralLinearGroup.map_det, Units.coe_map_inv,
      Units.val_mul, Prod.fst_mul]
    congr 1
    simp
  · dsimp only [blockDet, g₂, leviBlockDet]
    rw [← coe_inv_dyadicDiagonal_snd, ← coe_inv_dyadicDiagonal_snd,
      det_fromBlocks_levi_eq D.finiteSplitting D'.finiteSplitting
      D'.finiteSplitting.kCoord_mul_k _ _ (m := m.2) (by simpa only [Subgroup.coe_mul,
        Prod.snd_mul, Units.val_mul, D.adelicLevi_snd, map_one] using hm₂)
        (by simp only [dyadicDiagonal_snd]), dyadicDiagonal_def,
      GeneralLinearGroup.prodEquiv_apply, GeneralLinearGroup.map_det, Units.coe_map_inv,
      Units.val_mul, Prod.snd_mul]
    congr 1
    simp

/-- **Uniform Iwasawa determinant bound along the dyadic torus.** Let `D` be an isotropic splitting
of `V` along `p`, let `D′` be a second isotropic splitting of `V` along `r`, let `Z` be an
archimedean `r × n` left inverse of the frame `k′_∞` of `D′`, and let `K ⊆ G(s)` be compact.
There is `R₁ : ℝ` such that whenever `g ∈ K`, `κ ∈ K_max`, `x, u : p → ℕ`, and `m ∈ GL_r(𝔸)`
satisfy `g · m(δ(x), 1) · κ · k′ = k′ · m` componentwise and
`Z g_∞ k_∞ δ(x)_∞ = Z g_∞ k_∞ δ(u)_∞`, then `√|det m|_𝔸 ≤ (2^{d_∞})^{∑ u_i} · √R₁`, where
`d_∞ = #InfinitePlace(E)` and `δ(x) = diag(2_∞ ^ x i)`. -/
theorem exists_ideleNorm_iwasawa_det_le
    {n₀' r : Type*} [Fintype n₀'] [DecidableEq n₀'] [Fintype r] [DecidableEq r]
    {s₀' : n₀' → ℤˣ} {V₀' : FramedHermitianSpace E s₀'}
    (D' : IsotropicSplitting V.gram V₀'.gram r)
    (Z : Matrix r n (InfiniteAdeleRing E)) (hZ : Z * D'.infiniteSplitting.k = 1)
    {K : Set (adelicUnitaryGroup E s)} (hK : IsCompact K) :
    ∃ R₁ : ℝ, ∀ g ∈ K, ∀ κ ∈ adelicUnitaryGroup.maxCompact E s, ∀ x u : p → ℕ,
      ∀ m : GL r (InfiniteAdeleRing E) × GL r 𝔸ᶠ[E],
      (((g * D.adelicLevi (dyadicDiagonal E fun i ↦ (x i : ℤ), 1) * κ :
          adelicUnitaryGroup E s) : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 :
          Matrix n n (InfiniteAdeleRing E)) * D'.infiniteSplitting.k =
        D'.infiniteSplitting.k * (m.1 : Matrix r r (InfiniteAdeleRing E)) →
      (((g * D.adelicLevi (dyadicDiagonal E fun i ↦ (x i : ℤ), 1) * κ :
          adelicUnitaryGroup E s) : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 :
          Matrix n n 𝔸ᶠ[E]) * D'.finiteSplitting.k =
        D'.finiteSplitting.k * (m.2 : Matrix r r 𝔸ᶠ[E]) →
      Z * ((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 : Matrix n n (InfiniteAdeleRing E)) *
          D.infiniteSplitting.k *
          ((dyadicDiagonal E fun i ↦ (x i : ℤ)).1 : Matrix p p (InfiniteAdeleRing E)) =
        Z * ((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 : Matrix n n (InfiniteAdeleRing E)) *
          D.infiniteSplitting.k *
          ((dyadicDiagonal E fun i ↦ (u i : ℤ)).1 : Matrix p p (InfiniteAdeleRing E)) →
      √((GlobalNumberFields.ideleNorm
          (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.1) *
            IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.2)) :
          NNReal) : ℝ) ≤
        ((2 : ℝ) ^ Fintype.card (InfinitePlace E)) ^ (∑ i, u i) * √R₁ := by
  obtain ⟨C, hC, hmem⟩ := D.exists_isCompact_inv_det_mul_det_mem D' Z hZ hK
  obtain ⟨R₁, hR₁⟩ := GlobalNumberFields.exists_ideleNorm_le_of_isCompact hC
  refine ⟨R₁, fun g hg κ hκ x u m hm₁ hm₂ hu ↦ ?_⟩
  -- `|det(δ(u))|_𝔸 = ((2^{d_∞})^(∑ u_i))^2`, and `|det(δ(u))⁻¹ det m|_𝔸 ≤ R₁`.
  have hdu : ((GlobalNumberFields.ideleNorm (GeneralLinearGroup.det (GeneralLinearGroup.diagonal
      fun i ↦ GlobalNumberFields.twoInf E ^ (u i : ℤ))) : NNReal) : ℝ) =
      (((2 : ℝ) ^ Fintype.card (InfinitePlace E)) ^ ∑ i, u i) ^ 2 := by
    rw [GeneralLinearGroup.coe_ideleNorm_det_diagGL_twoInf_zpow,
      IsTotallyComplex.finrank_eq_two_mul_card_infinitePlace E, ← Nat.cast_sum, zpow_natCast]
    ring
  rw [← mul_inv_cancel_left (GeneralLinearGroup.det (GeneralLinearGroup.diagonal fun i ↦
      GlobalNumberFields.twoInf E ^ (u i : ℤ))) (IdeleGroup.ofInfiniteIdele (𝓞 E) E _ * _), map_mul,
    Units.val_mul, NNReal.coe_mul, Real.sqrt_mul (by positivity), hdu,
    Real.sqrt_sq (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (hR₁ _ (hmem g hg κ hκ x u m hm₁ hm₂ hu))) (by positivity)

end TauCeti.IsotropicSplitting
