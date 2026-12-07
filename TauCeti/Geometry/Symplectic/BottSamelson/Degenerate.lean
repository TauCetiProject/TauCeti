/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.BottSamelson.Restriction
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.LinearAlgebra.Projectivization.Constructions
import TauCeti.Topology.Algebra.Projectivization

/-!
# The word `121` Bott–Samelson form at the boundary weight `a = 0`

Let `X = {(L₁, P, L) | L₁ ⊆ P₀, L₁ ⊆ P, L ⊆ P}` be the Bott–Samelson variety of the word `121`
(`TauCeti.BottSamelson.variety`), with `L₁, L` lines and `P = ker m` a plane of `ℂ³`, the point
`[m]` of the dual plane, and `P₀ = ker e₂`, the point `[e₂]`. For weights `a, b, c` it carries the
restriction of `a σ₁ + b σ₂ + c σ₁` (`TauCeti.BottSamelson.varietyForm`), which is symplectic when
`a, b, c > 0` (`TauCeti.BottSamelson.isSymplectic_varietyForm`). This file treats the boundary
weight `a = 0`, where the moment map forgets the first line
(`TauCeti.BottSamelson.moment_zero_left`).

Let `π : X → ℂP² × ℂP²`, `π (L₁, P, L) = (P, L)`, be the projection to the flag manifold
(`TauCeti.BottSamelson.flagProjection`). At `a = 0` the form forgets the first line too: it is minus
the pullback along `π` of the form `2π (b ω_FS ⊕ c ω_FS)`
(`TauCeti.BottSamelson.varietyForm_zero_left`). So every tangent vector of `X` killed by `dπ` lies
in the kernel of the form, for all weights
(`TauCeti.BottSamelson.ker_mfderiv_flagProjection_le_ker_bilinFormAt_varietyForm_zero_left`). For
positive `b` and `c` the form `2π (b ω_FS ⊕ c ω_FS)` is Kähler and `π` is holomorphic, so the form
at `a = 0` is negative on `v` and `J v` unless `dπ v = 0`. Hence its kernel is exactly the kernel of
`dπ` (`TauCeti.BottSamelson.ker_bilinFormAt_varietyForm_zero_left`).

The kernel of `dπ` is nonzero exactly on the exceptional locus `E = {P = P₀}`
(`TauCeti.BottSamelson.injective_mfderiv_flagProjection_iff`):

* Over `P₀` the fibre of `π` is the projective line of the lines `L₁ ⊆ P₀`. Moving `L₁` along a
  straight line of an affine chart, with `P = P₀` and `L` fixed, gives a curve in `X` along which
  `π` is constant, with nonzero velocity.
* Off `P₀` the first line is determined by the plane: `L₁ = P ∩ P₀`, the cross product of the
  points `[m]` and `[e₂]` of the dual plane (`Projectivization.eq_cross_of_orthogonal`). So near
  such a point the inclusion of `X` factors as `(P, L) ↦ (P ∩ P₀, P, L)` after `π`, and since the
  inclusion is an immersion, so is `π`.

Therefore, for positive `b` and `c`, the form at `a = 0` is nondegenerate exactly off the
exceptional locus (`TauCeti.BottSamelson.nondegenerate_bilinFormAt_varietyForm_zero_left_iff`), and
for all weights it is not symplectic
(`TauCeti.BottSamelson.not_isSymplectic_varietyForm_zero_left`): it degenerates exactly along the
exceptional projective lines, which `π` and the moment map both collapse to points.

## Main definitions

* `TauCeti.BottSamelson.flagProjection`: the projection `(L₁, P, L) ↦ (P, L)` to the flag
  manifold.

## Main results

* `TauCeti.BottSamelson.varietyForm_zero_left`: at `a = 0` the form is minus the pullback along `π`
  of `2π (b ω_FS ⊕ c ω_FS)`.
* `TauCeti.BottSamelson.ker_bilinFormAt_varietyForm_zero_left`: for `b, c > 0` the kernel of the
  form at `a = 0` is the kernel of `dπ`.
* `TauCeti.BottSamelson.injective_mfderiv_flagProjection_iff`: `dπ` is injective exactly off the
  exceptional locus.
* `TauCeti.BottSamelson.nondegenerate_bilinFormAt_varietyForm_zero_left_iff`: for `b, c > 0` the
  form at `a = 0` is nondegenerate exactly off the exceptional locus.
* `TauCeti.BottSamelson.not_isSymplectic_varietyForm_zero_left`: at `a = 0` the form is not
  symplectic.

## References

* L. Escobar, *Brick manifolds and toric varieties of brick polytopes*, Electron. J. Combin. 23
  (2016), §3.2 (Bott–Samelson varieties inside products of Grassmannians).
* R. Bott and H. Samelson, *Applications of the theory of Morse to symmetric spaces*, Amer. J.
  Math. 80 (1958), 964–1029 (the manifolds of a word and their maps to the flag manifold).
-/

public section

noncomputable section

open Projectivization
open scoped ContDiff Manifold LinearAlgebra.Projectivization Topology

namespace TauCeti.BottSamelson

open SmoothAlmostComplexStructure

variable {b c : ℝ}

/-! ### The projection to the flag manifold -/

/-- The projection `π (L₁, P, L) = (P, L)` of the word `121` Bott–Samelson variety `X` to the flag
manifold of `ℂ³`, read in `ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)`: it forgets the first line `L₁`. -/
def flagProjection (x : variety) : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) :=
  x.val.2

@[simp]
theorem flagProjection_apply (x : variety) : flagProjection x = x.val.2 :=
  (rfl)

/-- The projection to the flag manifold is smooth for the underlying real manifolds. -/
theorem contMDiff_flagProjection :
    ContMDiff 𝓘(ℝ, Fin 3 → ℂ) (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ)) ∞ flagProjection :=
  contMDiff_snd.comp (isSmoothEmbedding_subtypeVal_variety_real ∞).contMDiff

/-- The projection to the flag manifold is pseudoholomorphic for the complex structure of `X` and
the product complex structure. -/
theorem isPseudoholomorphic_flagProjection :
    IsPseudoholomorphic (ofComplexManifold (Fin 3 → ℂ) variety)
      ((ofComplexManifold (Fin 2 → ℂ) (ℙ ℂ (Fin 3 → ℂ))).prod
        (ofComplexManifold (Fin 2 → ℂ) (ℙ ℂ (Fin 3 → ℂ)))) flagProjection :=
  isPseudoholomorphic_snd_prod.comp isPseudoholomorphic_subtypeVal_variety

/-! ### The form at `a = 0` -/

variable (b c) in
/-- **At `a = 0` the form forgets the first line.** The restriction of `0 σ₁ + b σ₂ + c σ₁` to `X`
is minus the pullback along `π (L₁, P, L) = (P, L)` of the form `2π (b ω_FS ⊕ c ω_FS)` on
`ℂP² × ℂP²`. -/
theorem varietyForm_zero_left :
    varietyForm 0 b c =
      -SmoothForm.mpullback flagProjection contMDiff_flagProjection
        ((2 * Real.pi) • ((b • ComplexProjectiveSpace.projectivizationFubiniStudyForm 2).prod
          (c • ComplexProjectiveSpace.projectivizationFubiniStudyForm 2))) := by
  rw [varietyForm_eq_neg_mpullback_kahlerAmbientForm, kahlerAmbientForm_def, zero_smul,
    SmoothTwoForm.prod_def 0, map_zero, zero_add, ← map_smul, SmoothForm.mpullback_mpullback]
  -- `flagProjection` is `Prod.snd ∘ Subtype.val` by definition.
  rfl

/-- The form `2π (b ω_FS ⊕ c ω_FS)` on `ℂP² × ℂP²` is compatible with the product complex structure
for positive weights. -/
private theorem compatible_flagForm (hb : 0 < b) (hc : 0 < c) :
    ((2 * Real.pi) • ((b • ComplexProjectiveSpace.projectivizationFubiniStudyForm 2).prod
      (c • ComplexProjectiveSpace.projectivizationFubiniStudyForm 2))).Compatible
      ((ofComplexManifold (Fin 2 → ℂ) (ℙ ℂ (Fin 3 → ℂ))).prod
        (ofComplexManifold (Fin 2 → ℂ) (ℙ ℂ (Fin 3 → ℂ)))) :=
  (compatible_prod
    ((ComplexProjectiveSpace.isKahler_projectivizationFubiniStudyForm 2).compatible.smul hb)
    ((ComplexProjectiveSpace.isKahler_projectivizationFubiniStudyForm 2).compatible.smul hc)).smul
      (mul_pos two_pos Real.pi_pos)

variable (b c) in
/-- **Tangent vectors of the fibres of `π` lie in the kernel of the form at `a = 0`.** For all
weights `b` and `c`, a tangent vector `v` of `X` with `dπ v = 0` pairs to zero with every tangent
vector under the restriction of `0 σ₁ + b σ₂ + c σ₁`. -/
theorem ker_mfderiv_flagProjection_le_ker_bilinFormAt_varietyForm_zero_left (x : variety) :
    LinearMap.ker (mfderiv 𝓘(ℝ, Fin 3 → ℂ) (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ))
        flagProjection x).toLinearMap ≤ LinearMap.ker ((varietyForm 0 b c).bilinFormAt x) := by
  intro v hv
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv
  rw [LinearMap.mem_ker]
  ext w
  rw [SmoothForm.bilinFormAt_apply, varietyForm_zero_left, SmoothBundleForm.eval₂_neg,
    SmoothForm.eval₂_mpullback, hv, SmoothBundleForm.eval₂_zero_left, neg_zero,
    LinearMap.zero_apply]

/-- **The kernel of the form at `a = 0` is the kernel of `dπ`.** For positive weights `b` and `c`,
a tangent vector of `X` pairs to zero with every tangent vector under the restriction of
`0 σ₁ + b σ₂ + c σ₁` exactly when it is killed by the derivative of the projection
`π (L₁, P, L) = (P, L)` to the flag manifold. -/
theorem ker_bilinFormAt_varietyForm_zero_left (hb : 0 < b) (hc : 0 < c) (x : variety) :
    LinearMap.ker ((varietyForm 0 b c).bilinFormAt x) =
      LinearMap.ker (mfderiv 𝓘(ℝ, Fin 3 → ℂ) (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ))
        flagProjection x).toLinearMap := by
  refine le_antisymm (fun v hv ↦ ?_)
    (ker_mfderiv_flagProjection_le_ker_bilinFormAt_varietyForm_zero_left b c x)
  rw [LinearMap.mem_ker] at hv
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  by_contra hne
  -- The form is negative on `v` and its complex rotation unless `dπ v = 0`.
  have hpos := SmoothTwoForm.tames_iff.1 (compatible_flagForm hb hc).tames _ _ hne
  have h0 := LinearMap.congr_fun hv (ofComplexManifold (Fin 3 → ℂ) variety x v)
  rw [SmoothForm.bilinFormAt_apply, varietyForm_zero_left, SmoothBundleForm.eval₂_neg,
    SmoothForm.eval₂_mpullback,
    (isPseudoholomorphic_flagProjection.isPseudoholomorphicAt x).mfderiv_apply_commute,
    LinearMap.zero_apply, neg_eq_zero] at h0
  exact hpos.ne' h0

/-! ### The exceptional fibres -/

/-- A curve `γ` through `x` along which `π` is constant, and along which a function `s` has
nonzero velocity, gives a nonzero tangent vector at `x` killed by `dπ`. -/
private theorem exists_ne_zero_mfderiv_flagProjection_eq_zero_of_curve {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {x : variety} {γ : ℝ → variety}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℂ) γ 0) (hγ0 : γ 0 = x)
    (hπ : ∀ t, flagProjection (γ t) = flagProjection x) {s : variety → F}
    (hs : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, F) s x) {w : F} (hw : w ≠ 0)
    (hsγ : HasDerivAt (s ∘ γ) w 0) :
    ∃ v : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) x, v ≠ 0 ∧
      mfderiv 𝓘(ℝ, Fin 3 → ℂ) (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ)) flagProjection x v = 0 := by
  subst hγ0
  refine ⟨mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℂ) γ 0 1, fun hv ↦ hw ?_, ?_⟩
  · -- The velocity `w` of `s ∘ γ` is `ds (γ' 0)`.
    have h := DFunLike.congr_fun hsγ.hasFDerivAt.hasMFDerivAt.mfderiv 1
    rw [mfderiv_comp 0 hs hγ, ContinuousLinearMap.comp_apply, hv, map_zero] at h
    -- The tangent spaces of `ℝ` and `F` are `ℝ` and `F` by definition.
    have h1 : ContinuousLinearMap.toSpanSingleton ℝ w (1 : ℝ) = w := by simp
    exact (h.trans h1).symm
  · have hc : flagProjection ∘ γ = fun _ ↦ flagProjection (γ 0) := funext hπ
    have h := mfderiv_comp 0 (contMDiff_flagProjection.mdifferentiableAt (by simp)) hγ
    rw [hc, mfderiv_const] at h
    exact (DFunLike.congr_fun h 1).symm

/-- Moving `i ≠ 2` normalized coordinates along the first affine coordinate does not change the
coordinate `2`. -/
private theorem insertNth_add_smul_single_apply_two {i : Fin 3} (hi : i ≠ 2) (z : Fin 2 → ℂ)
    (t : ℝ) :
    Fin.insertNth (α := fun _ ↦ ℂ) i 1 (z + t • (Pi.single 0 1 : Fin 2 → ℂ)) 2 =
      Fin.insertNth (α := fun _ ↦ ℂ) i 1 z 2 := by
  obtain h2 : (2 : Fin 3) = i.succAbove 1 := by
    fin_cases i
    · rfl
    · rfl
    · exact absurd rfl hi
  rw [h2, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
  simp

/-- Over `P₀`, moving the first line `L₁ ⊆ P₀` along the first affine coordinate of a standard chart
containing it stays in `X`: the coordinate `2` of its normalized coordinates remains zero. -/
private theorem affineChart_symm_add_smul_mem_variety {p L : ℙ ℂ (Fin 3 → ℂ)} {i : Fin 3}
    (hmem : (p, mk ℂ (Pi.single 2 1 : Fin 3 → ℂ) (by simp), L) ∈ variety) (hi : p ∈ affineOpen i)
    (t : ℝ) :
    ((affineChart i).symm (affineChart i p + t • (Pi.single 0 1 : Fin 2 → ℂ)),
      mk ℂ (Pi.single 2 1 : Fin 3 → ℂ) (by simp), L) ∈ variety := by
  -- `L₁ ⊆ P₀`: the normalized coordinates of `L₁` vanish at `2`, so `i ≠ 2`.
  have hp2 : Fin.insertNth (α := fun _ ↦ ℂ) i 1 (affineChart i p) 2 = 0 := by
    have h := ((mem_variety_iff _).1 hmem).1
    rwa [← mk_insertNth_affineChart hi, orthogonal_mk, dotProduct_single, mul_one] at h
  have hi2 : i ≠ 2 := by
    rintro rfl
    simp at hp2
  have h2 := (insertNth_add_smul_single_apply_two hi2 (affineChart i p) t).trans hp2
  refine (mem_variety_iff _).2 ⟨?_, ?_, ((mem_variety_iff _).1 hmem).2.2⟩
  · rwa [affineChart_symm_apply, orthogonal_mk, dotProduct_single, mul_one]
  · rwa [affineChart_symm_apply, orthogonal_mk, single_dotProduct, one_mul]

/-- **The exceptional fibres are tangent to the kernel of `dπ`.** Over the plane `P₀ = ker e₂`, the
first line `L₁` may move inside `P₀` with `P` and `L` fixed. In a standard chart of the first
factor this is a straight line, so `dπ` kills a nonzero tangent vector at every point of the
exceptional locus. -/
private theorem exists_ne_zero_mfderiv_flagProjection_eq_zero {x : variety}
    (hx : x.val.2.1 = mk ℂ (Pi.single 2 1 : Fin 3 → ℂ) (by simp)) :
    ∃ v : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) x, v ≠ 0 ∧
      mfderiv 𝓘(ℝ, Fin 3 → ℂ) (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ)) flagProjection x v = 0 := by
  obtain ⟨⟨p, P, L⟩, hmem⟩ := x
  dsimp only at hx
  subst hx
  obtain ⟨i, hi⟩ := exists_mem_affineOpen p
  -- The curve moving `L₁` along the straight line `ℓ` of the chart of `i`.
  set ℓ : ℝ → Fin 2 → ℂ := fun t ↦ affineChart i p + t • (Pi.single 0 1 : Fin 2 → ℂ) with hℓ
  let γ : ℝ → variety := fun t ↦ ⟨_, affineChart_symm_add_smul_mem_variety hmem hi t⟩
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℂ) ∞ γ := by
    rw [(isSmoothEmbedding_subtypeVal_variety_real ∞).contMDiff_iff_comp]
    have hsymm := (contMDiff_affineChart_symm (𝕜 := ℂ) (n := 2) i ∞).restrictScalars ℝ
    rw [modelWithCornersSelf_restrictScalars] at hsymm
    exact (hsymm.comp (by fun_prop : ContDiff ℝ ∞ ℓ).contMDiff).prodMk contMDiff_const
  have hγ0 : (affineChart i).symm (ℓ 0) = p := by
    simpa [hℓ] using (affineChart i).left_inv (by rwa [affineChart_source])
  -- The affine coordinates of `L₁` in the chart of `i`, a smooth function near `x`.
  have hs : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 2 → ℂ)
      (fun y : variety ↦ affineChart i y.val.1) ⟨(p, _, L), hmem⟩ := by
    have hchart := (contMDiffOn_affineChart (𝕜 := ℂ) (n := 2) i ∞).restrictScalars ℝ
    rw [modelWithCornersSelf_restrictScalars] at hchart
    exact ((hchart.contMDiffAt ((isOpen_affineOpen i).mem_nhds hi)).comp _
      (contMDiff_fst.comp (isSmoothEmbedding_subtypeVal_variety_real ∞).contMDiff).contMDiffAt
      ).mdifferentiableAt (by simp)
  refine exists_ne_zero_mfderiv_flagProjection_eq_zero_of_curve (hγ.mdifferentiableAt (by simp))
    (Subtype.ext (Prod.ext hγ0 rfl)) (fun _ ↦ rfl) hs (w := Pi.single 0 1) (by simp) ?_
  -- Read in the chart of `i`, the curve is the straight line `ℓ`.
  have hsγ : (fun y : variety ↦ affineChart i y.val.1) ∘ γ = ℓ :=
    funext fun t ↦ (affineChart i).right_inv (by simp)
  rw [hsγ]
  have h : HasDerivAt ℓ ((1 : ℝ) • (Pi.single 0 1 : Fin 2 → ℂ)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add _
  rwa [one_smul] at h

/-! ### Off the exceptional locus -/

/-- **Off `P₀` the first line is `P ∩ P₀`.** For a point `(L₁, P, L)` of `X` with `P ≠ P₀`, the
line `L₁`, orthogonal to the points `[m]` and `[e₂]` of `P = ker m` and `P₀ = ker e₂`, is their
cross product. -/
private theorem fst_eq_cross_of_mem_variety
    {y : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)} (hy : y ∈ variety)
    (hP : y.2.1 ≠ mk ℂ (Pi.single 2 1 : Fin 3 → ℂ) (by simp)) :
    y.1 = cross y.2.1 (mk ℂ (Pi.single 2 1 : Fin 3 → ℂ) (by simp)) :=
  eq_cross_of_orthogonal hP (orthogonal_comm.1 ((mem_variety_iff y).1 hy).2.1)
    ((mem_variety_iff y).1 hy).1

/-- The map `P ↦ P ∩ P₀`, the cross product with `[e₂]`, is smooth away from `[e₂]`: near `P` it
is `[v] ↦ [v × e₂]` in smooth local homogeneous coordinates `v`. -/
private theorem contMDiffAt_cross_single_two {P : ℙ ℂ (Fin 3 → ℂ)}
    (hP : P ≠ mk ℂ (Pi.single 2 1 : Fin 3 → ℂ) (by simp)) :
    ContMDiffAt 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) ∞
      (fun Q ↦ cross Q (mk ℂ (Pi.single 2 1 : Fin 3 → ℂ) (by simp))) P := by
  obtain ⟨F, hF, hFe⟩ := exists_contMDiffAt_eventually_eq_mk
    (contMDiffAt_id (I := 𝓘(ℂ, Fin 2 → ℂ)) (x := P) (n := ∞))
  have hG : ContMDiffAt 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) ∞
      (fun y ↦ crossProduct (F y) (Pi.single 2 1)) P :=
    (LinearMap.toContinuousLinearMap (crossProduct.flip (Pi.single 2 1 : Fin 3 → ℂ))).contDiff
      |>.contMDiff.contMDiffAt.comp P hF
  have hne : crossProduct (F P) (Pi.single 2 1) ≠ 0 := by
    obtain ⟨hFP, hPF⟩ := hFe.self_of_nhds
    exact fun h0 ↦ hP (hPF.trans ((mk_eq_mk_iff_crossProduct_eq_zero hFP (by simp)).2 h0))
  have h := (contMDiffAt_of_eventually_eq_mk (f := fun Q ↦ cross Q _) hG <|
    (hFe.and (hG.continuousAt.eventually_ne hne)).mono fun y ⟨⟨hy, hyF⟩, hne⟩ ↦
      ⟨hne, (congrArg (fun Q ↦ cross Q _) hyF).trans (cross_mk_of_cross_ne_zero hy (by simp) hne)⟩)
    |>.restrictScalars ℝ
  rwa [modelWithCornersSelf_restrictScalars] at h

/-- **Off the exceptional locus `dπ` is injective.** Near a point `(L₁, P, L)` of `X` with
`P ≠ P₀`, the inclusion of `X` factors through `π` as `(P, L) ↦ (P ∩ P₀, P, L)`, and the
inclusion is an immersion. -/
private theorem injective_mfderiv_flagProjection_of_ne {x : variety}
    (hx : x.val.2.1 ≠ mk ℂ (Pi.single 2 1 : Fin 3 → ℂ) (by simp)) :
    Function.Injective
      (mfderiv 𝓘(ℝ, Fin 3 → ℂ) (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ)) flagProjection x) := by
  let Φ : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) →
      ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) :=
    fun q ↦ (cross q.1 (mk ℂ (Pi.single 2 1 : Fin 3 → ℂ) (by simp)), q)
  have hΦ : MDifferentiableAt (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ))
      (𝓘(ℝ, Fin 2 → ℂ).prod (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ))) Φ (flagProjection x) :=
    (((contMDiffAt_cross_single_two hx).comp _ contMDiffAt_fst).prodMk
      contMDiffAt_id).mdifferentiableAt (by simp)
  have hopen : IsOpen {y : variety | y.val.2.1 ≠ mk ℂ (Pi.single 2 1 : Fin 3 → ℂ) (by simp)} :=
    isOpen_compl_singleton.preimage
      (continuous_fst.comp (continuous_snd.comp continuous_subtypeVal))
  have heq : (Subtype.val : variety → _) =ᶠ[𝓝 x] Φ ∘ flagProjection := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact Prod.ext (fst_eq_cross_of_mem_variety y.property hy) rfl
  refine injective_mfderiv_of_injective_mfderiv_comp hΦ
    (contMDiff_flagProjection.mdifferentiableAt (by simp)) ?_
  have h := (isSmoothEmbedding_subtypeVal_variety_real ∞).isImmersion.mfderiv_injective (by simp) x
  rw [heq.mfderiv_eq, ContinuousLinearMap.coe_comp] at h
  exact h.of_comp

/-- **`π` is an immersion exactly off the exceptional locus.** The derivative of the projection
`π (L₁, P, L) = (P, L)` to the flag manifold is injective at a point of `X` exactly when `P` is not
the plane `P₀ = ker e₂`, the point `[e₂]` of the dual plane. Over `P₀` the fibre of `π` is the
projective line of the lines `L₁ ⊆ P₀`, and `dπ` kills its tangent vectors. -/
theorem injective_mfderiv_flagProjection_iff (x : variety) :
    Function.Injective
        (mfderiv 𝓘(ℝ, Fin 3 → ℂ) (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ)) flagProjection x) ↔
      x.val.2.1 ≠ mk ℂ (Pi.single 2 1 : Fin 3 → ℂ) (by simp) := by
  refine ⟨fun h hx ↦ ?_, injective_mfderiv_flagProjection_of_ne⟩
  obtain ⟨v, hv, hv0⟩ := exists_ne_zero_mfderiv_flagProjection_eq_zero hx
  exact hv (h (hv0.trans (map_zero _).symm))

/-! ### Degeneracy of the form -/

/-- **The form at `a = 0` is degenerate exactly along the exceptional locus.** For positive weights
`b` and `c`, the restriction of `0 σ₁ + b σ₂ + c σ₁` to `X` is nondegenerate at a point
`(L₁, P, L)` exactly when `P` is not the plane `P₀ = ker e₂`. -/
theorem nondegenerate_bilinFormAt_varietyForm_zero_left_iff (hb : 0 < b) (hc : 0 < c)
    (x : variety) :
    ((varietyForm 0 b c).bilinFormAt x).Nondegenerate ↔
      x.val.2.1 ≠ mk ℂ (Pi.single 2 1 : Fin 3 → ℂ) (by simp) := by
  rw [← injective_mfderiv_flagProjection_iff, ← ContinuousLinearMap.coe_coe,
    ← LinearMap.ker_eq_bot, ← ker_bilinFormAt_varietyForm_zero_left hb hc,
    LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot]

variable (b c) in
/-- **At `a = 0` the form is degenerate.** For all weights `b` and `c`, the restriction of
`0 σ₁ + b σ₂ + c σ₁` to `X` is degenerate at the points of the exceptional locus, such as the
torus-fixed point `([e₀], [e₂], [e₀])`. -/
theorem not_isNondegenerate_varietyForm_zero_left : ¬(varietyForm 0 b c).IsNondegenerate := by
  intro h
  obtain ⟨v, hv, hv0⟩ :=
    exists_ne_zero_mfderiv_flagProjection_eq_zero (x := ⟨_, mk_single_mem_variety⟩) rfl
  refine hv (SmoothTwoForm.isNondegenerate_iff_separatingLeft.1 h _ v fun w ↦ ?_)
  have hker := ker_mfderiv_flagProjection_le_ker_bilinFormAt_varietyForm_zero_left b c _
    (LinearMap.mem_ker.2 hv0)
  rw [LinearMap.mem_ker] at hker
  simpa using LinearMap.congr_fun hker w

variable (b c) in
/-- At `a = 0` the restriction of `0 σ₁ + b σ₂ + c σ₁` to `X` is not a symplectic form. -/
theorem not_isSymplectic_varietyForm_zero_left : ¬(varietyForm 0 b c).IsSymplectic :=
  fun h ↦ not_isNondegenerate_varietyForm_zero_left b c h.isNondegenerate

end TauCeti.BottSamelson
