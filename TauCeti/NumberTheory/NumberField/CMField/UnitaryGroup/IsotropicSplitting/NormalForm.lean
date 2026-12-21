/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.AdelicIwasawa
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.DyadicDiagonal
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.Reduction
import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient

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
* `TauCeti.IsotropicSplitting.exists_ideleNorm_iwasawa_det_le`: uniform upper bound on the idele
  norm of the Iwasawa determinant `m` of `g · m(δ(x), 1) · κ` against a second splitting `D′`.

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
  have he_cont : Continuous e :=
    ((Continuous.generalLinearGroup_map (f := RingHom.fst _ _) continuous_fst).prodMk
      (Continuous.generalLinearGroup_map (f := RingHom.snd _ _) continuous_snd)).congr
      fun m ↦ (GeneralLinearGroup.prodEquiv_apply p (InfiniteAdeleRing E) 𝔸ᶠ[E] m).symm
  refine ⟨N ×ˢ ((adelicUnitaryGroup.maxCompact E s : Set (adelicUnitaryGroup E s)) * leviM '' M)⁻¹,
    hN.prod ((adelicUnitaryGroup.isCompact_maxCompact s).mul
      (hM.image (D.continuous_adelicLevi.comp (he_cont.prodMk continuous_const)))).inv,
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

/-- Componentwise Schur-complement determinant identity for `exists_ideleNorm_iwasawa_det_le`:
for any two isotropic splittings `S` (along `p`) and `S′` (along `r`) of a hermitian matrix `A`,
if `g₀ · m_S(δx, 1) · κ₀ · k′ = k′ · m₀` and `Z₀ g₀ k δx = Z₀ g₀ k δu` with `Z₀ k′ = 1`, then the
2×2 block matrix built from the complementary blocks and `δu⁻¹` has determinant
`(det δu)⁻¹ · det m₀`. -/
private theorem det_fromBlocks_levi_eq {R : Type*} [CommRing R] [StarRing R]
    {n n₀ n₀' p r : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀]
    [Fintype n₀'] [DecidableEq n₀'] [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
    {A : Matrix n n R} {A₀ : Matrix n₀ n₀ R} {A₀' : Matrix n₀' n₀' R}
    (S : IsotropicSplitting A A₀ p) (S' : IsotropicSplitting A A₀' r)
    {Z₀ : Matrix r n R} (hZ₀ : Z₀ * S'.k = 1) (g₀ κ₀ : Matrix n n R)
    {δx δu : GL p R} {m₀ : GL r R}
    (hm₀ : g₀ * ((S.levi (δx, 1) : GL n R) : Matrix n n R) * κ₀ * S'.k =
      S'.k * (m₀ : Matrix r r R))
    (hu₀ : Z₀ * g₀ * S.k * (δx : Matrix p p R) = Z₀ * g₀ * S.k * (δu : Matrix p p R)) :
    (Matrix.fromBlocks
      (Z₀ * g₀ * (S.l * ((δx⁻¹ : GL p R) : Matrix p p R)ᴴ * S.lCoord + S.ι * S.ιCoord) * κ₀ *
        S'.k)
      (Z₀ * g₀ * S.k) (-S.kCoord * κ₀ * S'.k) ((δu⁻¹ : GL p R) : Matrix p p R)).det =
      ((GeneralLinearGroup.det δu)⁻¹ : Rˣ) * (GeneralLinearGroup.det m₀ : Rˣ) := by
  have hm_eq : (m₀ : Matrix r r R) =
      Z₀ * g₀ * (S.l * ((δx⁻¹ : GL p R) : Matrix p p R)ᴴ * S.lCoord + S.ι * S.ιCoord) * κ₀ * S'.k +
      Z₀ * g₀ * S.k * (δu : Matrix p p R) * S.kCoord * κ₀ * S'.k := by
    rw [← Matrix.one_mul (m₀ : Matrix r r R), ← hZ₀, Matrix.mul_assoc, ← hm₀]
    simp only [S.val_levi, OneMemClass.coe_one, Units.val_one, Matrix.mul_one, Matrix.mul_add,
      Matrix.add_mul, ← Matrix.mul_assoc, hu₀, Matrix.coe_units_inv]
    abel
  let _ : Invertible ((δu⁻¹ : GL p R) : Matrix p p R) := ⟨(δu : Matrix p p R), by simp, by simp⟩
  have hinv : ⅟((δu⁻¹ : GL p R) : Matrix p p R) = (δu : Matrix p p R) :=
    invOf_eq_right_inv (by simp)
  rw [Matrix.det_fromBlocks₂₂, mul_comm]
  have hschur : Z₀ * g₀ * (S.l * ((δx⁻¹ : GL p R) : Matrix p p R)ᴴ * S.lCoord + S.ι * S.ιCoord) *
      κ₀ * S'.k - Z₀ * g₀ * S.k * ⅟((δu⁻¹ : GL p R) : Matrix p p R) * (-S.kCoord * κ₀ * S'.k) =
      (m₀ : Matrix r r R) := by
    rw [hm_eq, hinv]
    simp only [Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add, Matrix.mul_assoc]
  rw [hschur, ← GeneralLinearGroup.val_det_apply, ← GeneralLinearGroup.val_det_apply, map_inv,
    mul_comm]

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
      (((g * D.adelicLevi (GeneralLinearGroup.prodEquiv p (InfiniteAdeleRing E) 𝔸ᶠ[E]
          (GeneralLinearGroup.diagonal fun i ↦ GlobalNumberFields.twoInf E ^ (x i : ℤ)), 1) * κ :
          adelicUnitaryGroup E s) : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 :
          Matrix n n (InfiniteAdeleRing E)) * D'.infiniteSplitting.k =
        D'.infiniteSplitting.k * (m.1 : Matrix r r (InfiniteAdeleRing E)) →
      (((g * D.adelicLevi (GeneralLinearGroup.prodEquiv p (InfiniteAdeleRing E) 𝔸ᶠ[E]
          (GeneralLinearGroup.diagonal fun i ↦ GlobalNumberFields.twoInf E ^ (x i : ℤ)), 1) * κ :
          adelicUnitaryGroup E s) : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 :
          Matrix n n 𝔸ᶠ[E]) * D'.finiteSplitting.k =
        D'.finiteSplitting.k * (m.2 : Matrix r r 𝔸ᶠ[E]) →
      Z * ((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 : Matrix n n (InfiniteAdeleRing E)) *
          D.infiniteSplitting.k *
          ((GeneralLinearGroup.prodEquiv p (InfiniteAdeleRing E) 𝔸ᶠ[E]
            (GeneralLinearGroup.diagonal fun i ↦ GlobalNumberFields.twoInf E ^ (x i : ℤ))).1 :
              Matrix p p (InfiniteAdeleRing E)) =
        Z * ((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 : Matrix n n (InfiniteAdeleRing E)) *
          D.infiniteSplitting.k *
          ((GeneralLinearGroup.prodEquiv p (InfiniteAdeleRing E) 𝔸ᶠ[E]
            (GeneralLinearGroup.diagonal fun i ↦ GlobalNumberFields.twoInf E ^ (u i : ℤ))).1 :
              Matrix p p (InfiniteAdeleRing E)) →
      √((GlobalNumberFields.ideleNorm
          (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.1) *
            IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.2)) :
          NNReal) : ℝ) ≤
        ((2 : ℝ) ^ Fintype.card (InfinitePlace E)) ^ (∑ i, u i) * √R₁ := by
  let e := GeneralLinearGroup.prodEquiv p (InfiniteAdeleRing E) 𝔸ᶠ[E]
  let δ : (p → ℕ) → GL p 𝔸[E] :=
    fun x ↦ GeneralLinearGroup.diagonal fun i ↦ GlobalNumberFields.twoInf E ^ (x i : ℤ)
  let g₁ : adelicUnitaryGroup E s → Matrix n n (InfiniteAdeleRing E) :=
    fun g ↦ ((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 : Matrix n n (InfiniteAdeleRing E))
  let g₂ : adelicUnitaryGroup E s → Matrix n n 𝔸ᶠ[E] :=
    fun g ↦ ((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 : Matrix n n 𝔸ᶠ[E])
  -- Continuous block determinant whose value at `(g, κ, δ(u)⁻¹, δ(x)⁻¹)` is `det(δ(u))⁻¹ det(m)`.
  let blockDet : adelicUnitaryGroup E s × adelicUnitaryGroup E s ×
      Matrix p p 𝔸[E] × Matrix p p 𝔸[E] → 𝔸[E] := fun p4 ↦
    ((Matrix.fromBlocks
        (Z * g₁ p4.1 * (D.infiniteSplitting.l * (p4.2.2.2.map (RingHom.fst _ _))ᴴ *
          D.infiniteSplitting.lCoord + D.infiniteSplitting.ι * D.infiniteSplitting.ιCoord) *
          g₁ p4.2.1 * D'.infiniteSplitting.k)
        (Z * g₁ p4.1 * D.infiniteSplitting.k)
        (-D.infiniteSplitting.kCoord * g₁ p4.2.1 * D'.infiniteSplitting.k)
        (p4.2.2.1.map (RingHom.fst _ _))).det,
      (Matrix.fromBlocks
        (D'.finiteSplitting.kCoord * g₂ p4.1 *
          (D.finiteSplitting.l * (p4.2.2.2.map (RingHom.snd _ _))ᴴ * D.finiteSplitting.lCoord +
            D.finiteSplitting.ι * D.finiteSplitting.ιCoord) * g₂ p4.2.1 * D'.finiteSplitting.k)
        (D'.finiteSplitting.kCoord * g₂ p4.1 * D.finiteSplitting.k)
        (-D.finiteSplitting.kCoord * g₂ p4.2.1 * D'.finiteSplitting.k)
        (p4.2.2.1.map (RingHom.snd _ _))).det)
  have hcont_blockDet : Continuous blockDet := by
    have hg₁ : Continuous g₁ :=
      Units.continuous_val.comp (continuous_fst.comp continuous_subtypeVal)
    have hg₂ : Continuous g₂ :=
      Units.continuous_val.comp (continuous_snd.comp continuous_subtypeVal)
    have hm₁ : Continuous fun M : Matrix p p 𝔸[E] ↦ M.map (RingHom.fst _ _) :=
      continuous_id.matrix_map continuous_fst
    have hm₂ : Continuous fun M : Matrix p p 𝔸[E] ↦ M.map (RingHom.snd _ _) :=
      continuous_id.matrix_map continuous_snd
    exact Continuous.prodMk (by fun_prop) (by fun_prop)
  let box : Set (Matrix p p 𝔸[E]) := (GlobalNumberFields.closedAdeleBox E 1).matrix
  obtain ⟨R₁, hR₁⟩ := GlobalNumberFields.exists_ideleNorm_le_of_isCompact
    ((hK.prod ((adelicUnitaryGroup.isCompact_maxCompact s).prod
      ((GlobalNumberFields.isCompact_closedAdeleBox E 1).matrix.prod
        (GlobalNumberFields.isCompact_closedAdeleBox E 1).matrix))).image hcont_blockDet)
  refine ⟨R₁, fun g hg κ hκ x u m hm₁ hm₂ hu ↦ ?_⟩
  have hδinv (y : p → ℕ) : (((δ y)⁻¹ : GL p 𝔸[E]) : Matrix p p 𝔸[E]) ∈ box := by
    have hdiag : (((δ y)⁻¹ : GL p 𝔸[E]) : Matrix p p 𝔸[E]) =
        diagonal fun k ↦ ((GlobalNumberFields.twoInf E ^ (-(y k : ℤ)) : 𝔸[E]ˣ) : 𝔸[E]) := by
      rw [← map_inv, GeneralLinearGroup.coe_diagonal_apply]
      simp only [Pi.inv_apply, _root_.zpow_neg]
    rw [hdiag]
    refine (Matrix.diagonal_mem_matrix_iff
      (GlobalNumberFields.mem_closedAdeleBox.2 ⟨fun _ ↦ by simp, zero_mem _⟩)).2 fun i ↦
      GlobalNumberFields.mem_closedAdeleBox.2 ⟨fun w ↦ ?_, ?_⟩
    · have h := GlobalNumberFields.norm_fst_twoInf_zpow_mul_apply (K := E) (-(y i : ℤ)) 1 w
      simp only [mul_one] at h
      rw [h, Prod.fst_one, Pi.one_apply, norm_one, mul_one, NNReal.coe_one, _root_.zpow_neg,
        zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    · have h := GlobalNumberFields.snd_twoInf_zpow_mul (K := E) (-(y i : ℤ)) 1
      simp only [mul_one] at h
      rw [h]
      exact one_mem _
  -- Evaluate `blockDet` at `(g, κ, δ(u)⁻¹, δ(x)⁻¹)` to obtain `det(δ(u))⁻¹ * det(m)`.
  set d_m : IdeleGroup (𝓞 E) E :=
    IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.1) *
      IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.2)
  have hmem : (((GeneralLinearGroup.det (δ u))⁻¹ * d_m : 𝔸[E]ˣ) : 𝔸[E]) ∈
      blockDet '' (K ×ˢ ((adelicUnitaryGroup.maxCompact E s : Set (adelicUnitaryGroup E s)) ×ˢ
        (box ×ˢ box))) := by
    refine ⟨(g, κ, (((δ u)⁻¹ : GL p 𝔸[E]) : Matrix p p 𝔸[E]),
      (((δ x)⁻¹ : GL p 𝔸[E]) : Matrix p p 𝔸[E])), ⟨hg, hκ, hδinv u, hδinv x⟩, ?_⟩
    have hδ₂ (y : p → ℕ) : ((e (δ y)).2 : Matrix p p 𝔸ᶠ[E]) = 1 := by
      have h : ((e (δ y)).2 : Matrix p p 𝔸ᶠ[E]) =
          ((δ y : Matrix p p 𝔸[E]).map (RingHom.snd _ _)) := by
        ext i j
        rw [GeneralLinearGroup.prodEquiv_apply]
        dsimp only
        rw [GeneralLinearGroup.map_apply, Matrix.map_apply]
      rw [h, GeneralLinearGroup.coe_diagonal_apply, Matrix.diagonal_map (map_zero _)]
      simp_rw [GlobalNumberFields.coe_twoInf_zpow]
      exact Matrix.diagonal_one
    have hmap_fst (y : p → ℕ) : ((((δ y)⁻¹ : GL p 𝔸[E]) : Matrix p p 𝔸[E]).map (RingHom.fst _ _)) =
        (((e (δ y)).1⁻¹ : GL p (InfiniteAdeleRing E)) : Matrix p p _) := by
      ext i j
      rw [Matrix.map_apply, GeneralLinearGroup.prodEquiv_apply]
      dsimp only
      rw [← GeneralLinearGroup.map_inv, GeneralLinearGroup.map_apply]
    have hmap_snd (y : p → ℕ) : ((((δ y)⁻¹ : GL p 𝔸[E]) : Matrix p p 𝔸[E]).map (RingHom.snd _ _)) =
        (((e (δ y)).2⁻¹ : GL p 𝔸ᶠ[E]) : Matrix p p _) := by
      ext i j
      rw [Matrix.map_apply, GeneralLinearGroup.prodEquiv_apply]
      dsimp only
      rw [← GeneralLinearGroup.map_inv, GeneralLinearGroup.map_apply]
    refine Prod.ext ?_ ?_
    · dsimp only [blockDet, g₁]
      rw [hmap_fst u, hmap_fst x,
        det_fromBlocks_levi_eq D.infiniteSplitting D'.infiniteSplitting hZ _ _ (m₀ := m.1)
          (by simpa only [Subgroup.coe_mul, Prod.fst_mul, Units.val_mul, D.adelicLevi_fst,
            map_one] using hm₁) hu,
        GeneralLinearGroup.prodEquiv_apply, GeneralLinearGroup.map_det, Units.coe_map_inv,
        Units.val_mul, Prod.fst_mul]
      congr 1
      simp [d_m]
    · dsimp only [blockDet, g₂]
      rw [hmap_snd u, hmap_snd x,
        det_fromBlocks_levi_eq D.finiteSplitting D'.finiteSplitting
          D'.finiteSplitting.kCoord_mul_k _ _ (m₀ := m.2)
          (by simpa only [Subgroup.coe_mul, Prod.snd_mul, Units.val_mul, D.adelicLevi_snd,
            map_one] using hm₂) (by simp [hδ₂]),
        GeneralLinearGroup.prodEquiv_apply, GeneralLinearGroup.map_det, Units.coe_map_inv,
        Units.val_mul, Prod.snd_mul]
      congr 1
      simp [d_m]
  -- Deduce `√|det m|_𝔸 ≤ (2^{d_∞})^(∑ u_i) * √R₁` from `|det(δ(u))|_𝔸 = ((2^{d_∞})^(∑ u_i))^2`.
  have hd : Module.finrank ℚ E = 2 * Fintype.card (InfinitePlace E) := by
    rw [IsTotallyComplex.finrank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyComplex.nrRealPlaces_eq_zero, zero_add]
  have hdu : ((GlobalNumberFields.ideleNorm (GeneralLinearGroup.det (δ u)) : NNReal) : ℝ) =
      (((2 : ℝ) ^ Fintype.card (InfinitePlace E)) ^ ∑ i, u i) ^ 2 := by
    rw [GeneralLinearGroup.coe_ideleNorm_det_diagGL_twoInf_zpow, hd, ← Nat.cast_sum, zpow_natCast,
      ← pow_mul, ← pow_mul, ← pow_mul]
    congr 1; ring
  rw [← mul_inv_cancel_left (GeneralLinearGroup.det (δ u)) d_m, map_mul, Units.val_mul,
    NNReal.coe_mul, Real.sqrt_mul (by positivity), hdu, Real.sqrt_sq (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hR₁ _ hmem)) (by positivity)

end TauCeti.IsotropicSplitting
