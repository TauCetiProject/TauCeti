/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.AdelicIwasawa
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.Reduction
import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient
import TauCeti.NumberTheory.NumberField.Global.Adeles.RationalMatrices

/-!
# Parabolic normal form for a complete isotropic splitting

Let `E` be a CM field containing a primitive fourth and a primitive seventh root of unity, `V` a
hermitian space with an adelic frame of signs `s`, and `D` a complete rational isotropic splitting
of `V` along `p` (splitting `V` over an empty core `V₀` into `p` hyperbolic planes, with isotropic
frame `k`). Let `n(ν)` be the adelic unipotent element `D.adelicUnipotent hj 0 ν` and `a_x` the
adelic Levi element of the dyadic diagonal matrix `diag(2_∞ ^ x i)` for `x : p → ℤ`.

There is a compact set `Ω ⊆ M_p(𝔸) × G(s)` such that for every adelic point `g ∈ G(s)` and every
rational isometry `γ ∈ U(J)(E)` there exist `δ ∈ U(J)(E)`, `x : p → ℤ`, `y ∈ GL_p(E)` and
`ν ∈ M_p(𝔸)` such that:
* `(ν, a_x · n(ν)⁻¹ · δ⁻¹ · g) ∈ Ω` (equivalently `δ⁻¹ g = n(ν) a_x⁻¹ κ` with `(ν, κ) ∈ Ω`);
* `(δ⁻¹ γ) k = k y`, so `δ k` and `γ k` span the same rational Lagrangian.

## Main results

* `TauCeti.IsotropicSplitting.exists_isCompact_parabolic_normal_form`: the parabolic normal form
  for a complete splitting.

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

/-- Algebraic reduction step: conjugating a core-trivial Iwasawa factor `n(0, z) m(a, 1) κ⁻¹` by
the rational parabolic element `δ₀ = n(0, r) m(y⁻¹, 1)`. -/
private theorem rationalEmbedding_parabolic_mul_eq {j : Eˣ} (hj : star (j : E) = -j)
    {g κ : adelicUnitaryGroup E s} {γ : unitaryGroupOf V.gram}
    {a : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]}
    {z : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]}
    (h_iwa : (V.rationalEmbedding γ)⁻¹ * g * κ = D.adelicUnipotent hj 0 z * D.adelicLevi (a, 1))
    (y : GL p E) (r : Matrix p p E) :
    let yInf : GL p (InfiniteAdeleRing E) := GeneralLinearGroup.map (algebraMap E _) y⁻¹
    let yFin : GL p 𝔸ᶠ[E] := GeneralLinearGroup.map (algebraMap E _) y⁻¹
    let ν : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E] :=
      ((yInf : Matrix p p _) * z.1 * (yInf : Matrix p p _)ᴴ + r.map (algebraMap E _),
        (yFin : Matrix p p _) * z.2 * (yFin : Matrix p p _)ᴴ + r.map (algebraMap E _))
    let δ₀ : unitaryGroupOf V.gram := D.unipotent hj 0 r * D.levi (y⁻¹, 1)
    V.rationalEmbedding (γ * δ₀⁻¹)⁻¹ * g =
      D.adelicUnipotent hj 0 ν * D.adelicLevi ((yInf, yFin) * a, 1) * κ⁻¹ := by
  intro yInf yFin ν δ₀
  let w : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E] :=
    ((yInf : Matrix p p _) * z.1 * (yInf : Matrix p p _)ᴴ,
      (yFin : Matrix p p _) * z.2 * (yFin : Matrix p p _)ᴴ)
  have h_eq : (V.rationalEmbedding γ)⁻¹ * g =
      D.adelicUnipotent hj 0 z * D.adelicLevi (a, 1) * κ⁻¹ :=
    eq_mul_inv_of_mul_eq h_iwa
  have hδ₀ : V.rationalEmbedding δ₀ =
      D.adelicUnipotent hj 0 (r.map (algebraMap E _), r.map (algebraMap E _)) *
        D.adelicLevi ((yInf, yFin), 1) := by
    have h0 : ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ *
          (0 : Matrix n₀ p E).map (algebraMap E _),
        (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * (0 : Matrix n₀ p E).map (algebraMap E _)) = 0 := by
      simp [Matrix.map_zero, Matrix.mul_zero, Prod.zero_eq_mk]
    rw [map_mul, ← D.adelicUnipotent_eq_rationalEmbedding hj 0 r, h0,
      ← D.adelicLevi_eq_rationalEmbedding y⁻¹ 1, map_one]
  have hconj : D.adelicLevi ((yInf, yFin), 1) * D.adelicUnipotent hj 0 z =
      D.adelicUnipotent hj 0 w * D.adelicLevi ((yInf, yFin), 1) := by
    have h := D.adelicLevi_mul_adelicUnipotent_mul_inv_adelicLevi hj ((yInf, yFin), 1) 0 z
    have h0 : ((((1 : adelicUnitaryGroup E s₀) : GL n₀ (InfiniteAdeleRing E) × GL n₀ 𝔸ᶠ[E]).1 :
          Matrix n₀ n₀ _) * (0 : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]).1 *
          (yInf : Matrix p p _)ᴴ,
        (((1 : adelicUnitaryGroup E s₀) : GL n₀ (InfiniteAdeleRing E) × GL n₀ 𝔸ᶠ[E]).2 :
          Matrix n₀ n₀ _) * (0 : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]).2 *
          (yFin : Matrix p p _)ᴴ) = 0 := by
      simp [Matrix.mul_zero, Matrix.zero_mul, Prod.zero_eq_mk]
    rw [h0] at h
    exact mul_inv_eq_iff_eq_mul.mp h
  have hadd : D.adelicUnipotent hj 0 (r.map (algebraMap E _), r.map (algebraMap E _)) *
      D.adelicUnipotent hj 0 w = D.adelicUnipotent hj 0 ν := by
    rw [D.adelicUnipotent_mul_adelicUnipotent]
    congr 1
    · exact add_zero 0
    · refine Prod.ext ?_ ?_ <;> simp [ν, w, add_comm]
  calc V.rationalEmbedding (γ * δ₀⁻¹)⁻¹ * g
    _ = V.rationalEmbedding δ₀ * ((V.rationalEmbedding γ)⁻¹ * g) := by
        simp [_root_.mul_inv_rev, map_mul, map_inv, mul_assoc]
    _ = D.adelicUnipotent hj 0 (r.map (algebraMap E _), r.map (algebraMap E _)) *
          (D.adelicLevi ((yInf, yFin), 1) * D.adelicUnipotent hj 0 z) *
          D.adelicLevi (a, 1) * κ⁻¹ := by
        rw [hδ₀, h_eq]; group
    _ = D.adelicUnipotent hj 0 ν * D.adelicLevi ((yInf, yFin) * a, 1) * κ⁻¹ := by
        rw [hconj, ← mul_assoc, hadd, mul_assoc (D.adelicUnipotent hj 0 ν),
          ← map_mul, Prod.mk_mul_mk, one_mul]

/-- Continuity of the adelic Levi map composed with `GeneralLinearGroup.prodEquiv` on `GL_p(𝔸)`. -/
private theorem continuous_adelicLevi_prodEquiv :
    Continuous fun m : GL p 𝔸[E] ↦
      D.adelicLevi (GeneralLinearGroup.prodEquiv p (InfiniteAdeleRing E) 𝔸ᶠ[E] m, 1) :=
  D.continuous_adelicLevi.comp <|
    (((continuous_fst (X := InfiniteAdeleRing E) (Y := 𝔸ᶠ[E])
        |>.generalLinearGroup_map (f := RingHom.fst _ _) (n := p)).prodMk
      (continuous_snd (X := InfiniteAdeleRing E) (Y := 𝔸ᶠ[E])
        |>.generalLinearGroup_map (f := RingHom.snd _ _) (n := p))).congr fun m ↦
      (GeneralLinearGroup.prodEquiv_apply p (InfiniteAdeleRing E) 𝔸ᶠ[E] m).symm).prodMk
      continuous_const

/-- **Parabolic normal form for a complete isotropic splitting.** Let `E` contain a primitive fourth
and a primitive seventh root of unity, let `D` be a complete rational isotropic splitting of `V`
along `p` (empty core `n₀`), and let `j` be a unit of `E` with `star j = -j`. There is a compact
set `Ω ⊆ M_p(𝔸) × G(s)` such that for every `g ∈ G(s)` and every rational isometry `γ ∈ U(J)(E)`
there exist `δ ∈ U(J)(E)`, `x : p → ℤ`, `y ∈ GL_p(E)` and `ν ∈ M_p(𝔸)` with
`(ν, m(D(x), 1) · n(0, ν)⁻¹ · δ⁻¹ · g) ∈ Ω` and `(δ⁻¹ γ) k = k y`. -/
theorem exists_isCompact_parabolic_normal_form [IsEmpty n₀] {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) {j : Eˣ} (hj : star (j : E) = -j) :
    ∃ Ω : Set ((Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) × adelicUnitaryGroup E s),
      IsCompact Ω ∧
      ∀ (g : adelicUnitaryGroup E s) (γ : unitaryGroupOf V.gram),
        ∃ (δ : unitaryGroupOf V.gram) (x : p → ℤ) (y : GL p E)
          (ν : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]),
          (ν, D.adelicLevi (GeneralLinearGroup.prodEquiv p (InfiniteAdeleRing E) 𝔸ᶠ[E]
                (GeneralLinearGroup.diagonal fun i ↦ GlobalNumberFields.twoInf E ^ x i), 1) *
              (D.adelicUnipotent hj 0 ν)⁻¹ * V.rationalEmbedding δ⁻¹ * g) ∈ Ω ∧
          (((δ⁻¹ * γ : unitaryGroupOf V.gram) : GL n E) : Matrix n n E) * D.k =
            D.k * (y : Matrix p p E) := by
  -- Compact covering sets for the additive shift `N` and `GL_p(𝔸)` reduction `M`
  obtain ⟨N, hN, hN_cover⟩ := GlobalNumberFields.exists_isCompact_forall_exists_add_map_mem E p p
  obtain ⟨M, _, hM, hM_red⟩ :=
    GeneralLinearGroup.exists_isCompact_forall_exists_inv_mul_map_mul_inv_diagGL_mem
      (K := E) (ι := p)
  let leviM : GL p 𝔸[E] → adelicUnitaryGroup E s := fun m ↦
    D.adelicLevi (GeneralLinearGroup.prodEquiv p (InfiniteAdeleRing E) 𝔸ᶠ[E] m, 1)
  refine ⟨N ×ˢ ((adelicUnitaryGroup.maxCompact E s : Set (adelicUnitaryGroup E s)) * leviM '' M)⁻¹,
    hN.prod ((adelicUnitaryGroup.isCompact_maxCompact s).mul
      (hM.image D.continuous_adelicLevi_prodEquiv)).inv, fun g γ ↦ ?_⟩
  -- Iwasawa decomposition of `γ⁻¹ g`, `GL_p` reduction of `a`, and additive shift of `y⁻¹ z (y⁻¹)ᴴ`
  obtain ⟨κ, hκ, a, -, -, c, z, g₀, h_iwa⟩ :=
    exists_mem_maxCompact_mul_eq_adelicUnipotent_mul_adelicLevi h₄ h₇ D hj (0 : p → ℕ)
      ((V.rationalEmbedding γ)⁻¹ * g)
  obtain rfl : c = 0 := Subsingleton.elim c 0; obtain rfl : g₀ = 1 := Subsingleton.elim g₀ 1
  let aA : GL p 𝔸[E] := (GeneralLinearGroup.prodEquiv p (InfiniteAdeleRing E) 𝔸ᶠ[E]).symm a
  obtain ⟨x, y, hm, -⟩ := hM_red aA
  let yInf : GL p (InfiniteAdeleRing E) := GeneralLinearGroup.map (algebraMap E _) y⁻¹
  let yFin : GL p 𝔸ᶠ[E] := GeneralLinearGroup.map (algebraMap E _) y⁻¹
  obtain ⟨r, hr⟩ := hN_cover ((yInf : Matrix p p _) * z.1 * (yInf : Matrix p p _)ᴴ,
    (yFin : Matrix p p _) * z.2 * (yFin : Matrix p p _)ᴴ)
  let ν : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E] :=
    ((yInf : Matrix p p _) * z.1 * (yInf : Matrix p p _)ᴴ + r.map (algebraMap E _),
      (yFin : Matrix p p _) * z.2 * (yFin : Matrix p p _)ᴴ + r.map (algebraMap E _))
  let δ₀ : unitaryGroupOf V.gram := D.unipotent hj 0 r * D.levi (y⁻¹, 1)
  refine ⟨γ * δ₀⁻¹, x, y⁻¹, ν, ⟨hr, ?_⟩, ?_⟩
  -- Normal-form membership in `(K_max * leviM '' M)⁻¹`
  · set d := GeneralLinearGroup.prodEquiv p (InfiniteAdeleRing E) 𝔸ᶠ[E]
      (GeneralLinearGroup.diagonal fun i ↦ GlobalNumberFields.twoInf E ^ x i)
    set m : GL p 𝔸[E] := aA⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸[E]) y *
      (GeneralLinearGroup.diagonal fun i ↦ GlobalNumberFields.twoInf E ^ x i)⁻¹
    have hprod : d * ((yInf, yFin) * a) =
        (GeneralLinearGroup.prodEquiv p (InfiniteAdeleRing E) 𝔸ᶠ[E] m)⁻¹ := by
      simp only [d, m, aA, map_mul, map_inv, MulEquiv.apply_symm_apply,
        GlobalNumberFields.prodEquiv_map_algebraMap_generalLinearGroup, _root_.mul_inv_rev,
        inv_inv, Prod.inv_mk, yInf, yFin, mul_assoc]
    refine Set.mem_inv.mpr ⟨κ, hκ, leviM m, Set.mem_image_of_mem leviM hm, ?_⟩
    dsimp only; rw [← inv_inv (κ * leviM m), _root_.mul_inv_rev]; congr 1
    simp only [leviM, ← map_inv, Prod.inv_mk, inv_one, ← hprod]
    rw [mul_assoc _ _ g, D.rationalEmbedding_parabolic_mul_eq hj h_iwa y r,
      mul_assoc (D.adelicLevi (d, 1)), mul_assoc (D.adelicUnipotent hj 0 ν),
      inv_mul_cancel_left, ← mul_assoc (D.adelicLevi (d, 1)), ← map_mul]
    simp only [Prod.mul_def, one_mul, d, yInf, yFin]
  -- Lagrangian preservation: `(δ⁻¹ γ) k = δ₀ k = k y⁻¹`
  · rw [_root_.mul_inv_rev, inv_inv, inv_mul_cancel_right]
    simp only [δ₀, Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc, D.levi_mul_k]
    rw [← Matrix.mul_assoc, D.unipotent_mul_k]

end TauCeti.IsotropicSplitting
