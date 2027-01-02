/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Radial.Contraction
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Diffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

/-!
# Radial contractions as local diffeomorphisms

On a finite-dimensional real normed space, the Euclidean radial contraction with a nonnegative
parameter is a local diffeomorphism. Families of these contractions preserve manifold smoothness
for every regularity at most `∞`.

For a positive radius `r`, the contraction with parameter `r⁻²` is packaged as a `C^n` partial
diffeomorphism `TauCeti.radialContractionPartialDiffeomorph` with source `univ` and target
`Euclidean.ball c r`. Composing its inverse with a restricted extended chart shrinks any
neighbourhood of an interior point of a `C^n` manifold (`n ≤ ∞`) to an open submanifold `C^n`
diffeomorphic to the entire model space `E`
(`TauCeti.exists_diffeomorph_modelSpace_of_isInteriorPoint` and
`TauCeti.exists_diffeomorph_modelSpace`). On a manifold without boundary, every neighbourhood of
a point therefore contains a small embedded ball, the image of an injective local diffeomorphism
from any normed space of the same dimension
(`TauCeti.exists_isLocalDiffeomorph_injective_apply_zero_eq`).

Composing with the inverse contraction in one factor, a partial diffeomorphism to a product `V × E`
restricts to one whose target is the product of a ball of `V` and the whole of `E`, up to a change
of the coordinate in `E` alone (`PartialDiffeomorph.exists_target_eq_ball_prod_univ`).
-/

public section

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff Pointwise

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ∞ω}

/-- A radial contraction with nonnegative parameter is a local diffeomorphism. -/
theorem isLocalDiffeomorph_radialContraction (c : E) (hn : n ≤ ∞) {κ : ℝ} (hκ : 0 ≤ κ) :
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) n (radialContraction c κ) := by
  rcases hκ.eq_or_lt with rfl | hκ
  · have : radialContraction c 0 = id := funext (radialContraction_zero c)
    rw [this]
    exact (Diffeomorph.refl 𝓘(ℝ, E) E n).isLocalDiffeomorph
  obtain ⟨Θ, hsource, hΘ, hΘsymm, hΘeq⟩ := exists_radialContraction_eq_openPartialHomeomorph c hκ
  exact fun y => isLocalDiffeomorphAt_of_eqOn
    (Φ := PartialDiffeomorph.ofOpenPartialHomeomorph Θ (hΘ.of_le hn) (hΘsymm.of_le hn))
    (by simp [hsource])
    fun z _ => by simp [← hΘeq]

/-- A `C^n` family of radial contractions with nonnegative parameters, applied to a `C^n`
family of points, is `C^n` for `n ≤ ∞`. -/
theorem contMDiff_radialContraction {E' H' X : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace X]
    [ChartedSpace H' X] (c : E) (hn : n ≤ ∞) {κ : X → ℝ} {y : X → E} (hκ : ContMDiff J 𝓘(ℝ) n κ)
    (hκ₀ : ∀ x, 0 ≤ κ x) (hy : ContMDiff J 𝓘(ℝ, E) n y) :
    ContMDiff J 𝓘(ℝ, E) n fun x => radialContraction c (κ x) (y x) :=
  ((contDiffOn_radialContraction c).of_le hn).contMDiffOn.comp_contMDiff (hκ.prodMk_space hy)
    fun x => add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (hκ₀ x) (sq_nonneg _))

/-- For `r > 0` and `n ≤ ∞`, the radial contraction about `c` with parameter `r⁻²` as a `C^n`
partial diffeomorphism of `E` with source `univ` and target `Euclidean.ball c r`. -/
def radialContractionPartialDiffeomorph (c : E) (hn : n ≤ ∞) {r : ℝ} (hr : 0 < r) :
    PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E n :=
  let h := exists_radialContraction_eq_openPartialHomeomorph c (κ := r⁻¹ ^ 2) (by positivity)
  PartialDiffeomorph.ofOpenPartialHomeomorph h.choose
    (h.choose_spec.2.1.of_le hn) (h.choose_spec.2.2.1.of_le hn)

/-- The forward map of `radialContractionPartialDiffeomorph` is `radialContraction c (r⁻¹ ^ 2)`. -/
@[simp]
theorem coe_radialContractionPartialDiffeomorph (c : E) (hn : n ≤ ∞) {r : ℝ} (hr : 0 < r) :
    ⇑(radialContractionPartialDiffeomorph c hn hr) = radialContraction c (r⁻¹ ^ 2) := by
  let h := exists_radialContraction_eq_openPartialHomeomorph c (κ := r⁻¹ ^ 2) (by positivity)
  ext x
  rw [radialContractionPartialDiffeomorph,
    PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv]
  exact congrFun h.choose_spec.2.2.2 x

/-- The source of `radialContractionPartialDiffeomorph` is `Set.univ`. -/
@[simp]
theorem radialContractionPartialDiffeomorph_source (c : E) (hn : n ≤ ∞) {r : ℝ} (hr : 0 < r) :
    (radialContractionPartialDiffeomorph c hn hr).source = univ := by
  let h := exists_radialContraction_eq_openPartialHomeomorph c (κ := r⁻¹ ^ 2) (by positivity)
  rw [radialContractionPartialDiffeomorph,
    PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv]
  exact h.choose_spec.1

/-- The target of `radialContractionPartialDiffeomorph` is `Euclidean.ball c r`. -/
@[simp]
theorem radialContractionPartialDiffeomorph_target (c : E) (hn : n ≤ ∞) {r : ℝ} (hr : 0 < r) :
    (radialContractionPartialDiffeomorph c hn hr).target = Euclidean.ball c r := by
  rw [← (radialContractionPartialDiffeomorph c hn hr).image_source_eq_target,
    radialContractionPartialDiffeomorph_source, image_univ, coe_radialContractionPartialDiffeomorph,
    range_radialContraction c hr]

/-- `radialContractionPartialDiffeomorph` fixes its centre `c`. -/
@[simp]
theorem radialContractionPartialDiffeomorph_self (c : E) (hn : n ≤ ∞) {r : ℝ} (hr : 0 < r) :
    radialContractionPartialDiffeomorph c hn hr c = c := by
  simp

/-- Every neighbourhood `U` of an interior point `x₀` of a `C^n` manifold (`n ≤ ∞`) contains an
open neighbourhood `W` of `x₀` admitting a `C^n` diffeomorphism onto the whole model space `E`
sending `x₀` to `0`. -/
theorem exists_diffeomorph_modelSpace_of_isInteriorPoint
    {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I n M]
    (hn : n ≤ ∞) {x₀ : M} (hx₀ : I.IsInteriorPoint x₀) {U : Set M} (hU : U ∈ 𝓝 x₀) :
    ∃ (W : TopologicalSpace.Opens M) (hx₀W : x₀ ∈ W) (Φ : W ≃ₘ^n⟮I, 𝓘(ℝ, E)⟯ E),
      (W : Set M) ⊆ U ∧ Φ ⟨x₀, hx₀W⟩ = 0 := by
  obtain ⟨U₀, hU₀U, hU₀open, hx₀U₀⟩ := mem_nhds_iff.1 hU
  let ψ := (extChartPartialDiffeomorph I n x₀).restrOpen U₀ hU₀open
  have hx₀ψ : x₀ ∈ ψ.source := by
    rw [PartialDiffeomorph.restrOpen_source]
    exact ⟨(mem_extChartPartialDiffeomorph_source I n x₀).2 hx₀, hx₀U₀⟩
  set z₀ : E := ψ x₀
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, Euclidean.ball z₀ r ⊆ ψ.target :=
    Euclidean.nhds_basis_ball.mem_iff.1 (ψ.open_target.mem_nhds (ψ.map_source hx₀ψ))
  let τ : E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E := Diffeomorph.smulAdd (𝕜 := ℝ) (n := n) 1 z₀ one_ne_zero
  let ρ := radialContractionPartialDiffeomorph z₀ hn hr
  let Ξ : PartialDiffeomorph 𝓘(ℝ, E) I E M n := (τ.toPartialDiffeomorph.trans ρ).trans ψ.symm
  have hΞsource : Ξ.source = univ := by
    rw [PartialDiffeomorph.trans_source, PartialDiffeomorph.trans_source,
      PartialDiffeomorph.coe_trans]
    have hτsource : τ.toPartialDiffeomorph.source = univ := by simp
    rw [hτsource, radialContractionPartialDiffeomorph_source, preimage_univ, univ_inter,
      univ_inter]
    exact eq_univ_of_forall fun y ↦
      hball (by simpa [ρ] using radialContraction_mem_ball z₀ (τ y) hr)
  have hΞ0 : Ξ 0 = x₀ := by
    simp only [Ξ, PartialDiffeomorph.coe_trans, Function.comp_apply]
    have hτ0 : τ.toPartialDiffeomorph 0 = z₀ := by simp [τ]
    rw [hτ0, radialContractionPartialDiffeomorph_self]
    exact ψ.left_inv hx₀ψ
  have hx₀Ξ : x₀ ∈ Ξ.target := hΞ0 ▸ Ξ.map_source (hΞsource ▸ mem_univ 0)
  let W : TopologicalSpace.Opens M := ⟨Ξ.target, Ξ.open_target⟩
  have hS : (⟨Ξ.source, Ξ.open_source⟩ : TopologicalSpace.Opens E) = ⊤ :=
    TopologicalSpace.Opens.ext hΞsource
  let Φ : W ≃ₘ^n⟮I, 𝓘(ℝ, E)⟯ E :=
    Ξ.toDiffeomorphSourceTarget.symm.trans (Diffeomorph.ofTop _ hS)
  refine ⟨W, hx₀Ξ, Φ, ?_, ?_⟩
  · rw [TopologicalSpace.Opens.coe_mk]
    intro y hy
    rw [PartialDiffeomorph.trans_target] at hy
    have hy' : y ∈ ψ.source := by simpa using hy.1
    rw [PartialDiffeomorph.restrOpen_source] at hy'
    exact hU₀U hy'.2
  · simp only [Φ, Diffeomorph.coe_trans, Function.comp_apply, Diffeomorph.ofTop_apply, ← hΞ0]
    rw [Ξ.toDiffeomorphSourceTarget_symm_apply_coe]
    exact Ξ.left_inv (hΞsource ▸ mem_univ 0)

/-- On a boundaryless `C^n` manifold (`n ≤ ∞`), every neighbourhood `U` of `x₀` contains an open
neighbourhood `W` of `x₀` admitting a `C^n` diffeomorphism onto the whole model space `E` sending
`x₀` to `0`. -/
theorem exists_diffeomorph_modelSpace
    {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I n M] [BoundarylessManifold I M]
    (hn : n ≤ ∞) (x₀ : M) {U : Set M} (hU : U ∈ 𝓝 x₀) :
    ∃ (W : TopologicalSpace.Opens M) (hx₀W : x₀ ∈ W) (Φ : W ≃ₘ^n⟮I, 𝓘(ℝ, E)⟯ E),
      (W : Set M) ⊆ U ∧ Φ ⟨x₀, hx₀W⟩ = 0 :=
  exists_diffeomorph_modelSpace_of_isInteriorPoint hn BoundarylessManifold.isInteriorPoint hU

/-- **Small embedded balls.** Every neighbourhood `U` of a point `p` of a `C^n` manifold without
boundary (`n ≤ ∞`) contains the image of an injective `C^n` local diffeomorphism from any given
normed space of the dimension of the manifold, sending `0` to `p`. -/
theorem exists_isLocalDiffeomorph_injective_apply_zero_eq
    {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I n M] [BoundarylessManifold I M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hn : n ≤ ∞) (hF : Module.finrank ℝ F = Module.finrank ℝ E) (p : M) {U : Set M}
    (hU : U ∈ 𝓝 p) :
    ∃ κ : F → M, IsLocalDiffeomorph 𝓘(ℝ, F) I n κ ∧ Function.Injective κ ∧ range κ ⊆ U ∧
      κ 0 = p := by
  obtain ⟨W, hpW, Φ, hWU, hΦ⟩ := exists_diffeomorph_modelSpace (I := I) hn p hU
  let L : F ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq hF
  let Ψ : F ≃ₘ^n⟮𝓘(ℝ, F), I⟯ W := (L.toContDiffDiffeomorph n).trans Φ.symm
  refine ⟨Subtype.val ∘ Ψ, ?_, Subtype.val_injective.comp Ψ.injective, ?_, ?_⟩
  · exact (Ψ.isLocalDiffeomorph_comp_diffeomorph_iff le_rfl).2 isLocalDiffeomorph_subtype_val
  · rintro _ ⟨x, rfl⟩
    exact hWU (Ψ x).property
  · have : Ψ 0 = ⟨p, hpW⟩ := by
      rw [← Φ.symm_apply_apply ⟨p, hpW⟩, hΦ]
      simp [Ψ]
    rw [Function.comp_apply, this]

omit [FiniteDimensional ℝ E] in
/-- The product of the identity on an open set of `V` and the inverse of a partial diffeomorphism of
`E`, as a partial diffeomorphism of the normed space `V × E`. -/
private theorem exists_eq_id_prodMap_symm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (κ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E n) {B : Set V} (hB : IsOpen B) :
    ∃ Ξ : PartialDiffeomorph 𝓘(ℝ, V × E) 𝓘(ℝ, V × E) (V × E) (V × E) n,
      Ξ.source = B ×ˢ κ.target ∧ Ξ.target = B ×ˢ κ.source ∧ ∀ z, Ξ z = (z.1, κ.symm z.2) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact ⟨((ContinuousLinearEquiv.refl ℝ V).toPartialDiffeomorph.restrOpen B hB).prod κ.symm,
    by simp, by simp, fun z ↦ by simp⟩

/-- **Partial diffeomorphisms onto a ball times a vector space.** Let `Φ` be a `C^n` partial
diffeomorphism (`n ≤ ∞`) from a manifold to a product `V × E` of normed spaces, with `E`
finite-dimensional, and let `x` be a point of its source. After restricting `Φ` and changing the
coordinate in `E` by a `C^n` partial diffeomorphism `ρ` of `E` that fixes the coordinate of `x`, its
target is the product of a ball of `V` and the whole of `E`. -/
theorem _root_.PartialDiffeomorph.exists_target_eq_ball_prod_univ
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E' H M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E' H} [TopologicalSpace M] [ChartedSpace H M]
    (Φ : PartialDiffeomorph I 𝓘(ℝ, V × E) M (V × E) n) (hn : n ≤ ∞) {x : M} (hx : x ∈ Φ.source) :
    ∃ (Ψ : PartialDiffeomorph I 𝓘(ℝ, V × E) M (V × E) n)
      (ρ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E n) (r : ℝ),
      0 < r ∧ x ∈ Ψ.source ∧ Ψ.source ⊆ Φ.source ∧
        Ψ.target = Metric.ball (Φ x).1 r ×ˢ univ ∧ ρ (Φ x).2 = (Φ x).2 ∧
        ∀ y ∈ Ψ.source, (Φ y).2 ∈ ρ.source ∧ Ψ y = ((Φ y).1, ρ (Φ y).2) := by
  obtain ⟨⟨r, r'⟩, ⟨hr, hr'⟩, hball⟩ :=
    (Metric.nhds_basis_ball.prod_nhds Euclidean.nhds_basis_ball).mem_iff.1
      (Φ.open_target.mem_nhds (Φ.map_source hx))
  let κ := radialContractionPartialDiffeomorph (Φ x).2 hn hr'
  have hκs : κ.source = univ := radialContractionPartialDiffeomorph_source _ hn hr'
  have hκt : κ.target = Euclidean.ball (Φ x).2 r' :=
    radialContractionPartialDiffeomorph_target _ hn hr'
  have hκx : κ (Φ x).2 = (Φ x).2 := radialContractionPartialDiffeomorph_self _ hn hr'
  obtain ⟨Ξ, hΞs, hΞt, hΞ⟩ :=
    exists_eq_id_prodMap_symm κ (Metric.isOpen_ball (x := (Φ x).1) (ε := r))
  refine ⟨Φ.trans Ξ, κ.symm, r, hr, ?_, ?_, ?_, ?_, fun y hy ↦ ?_⟩
  · rw [PartialDiffeomorph.trans_source, hΞs, hκt]
    exact ⟨hx, Metric.mem_ball_self hr, Euclidean.mem_ball_self hr'⟩
  · rw [PartialDiffeomorph.trans_source]
    exact inter_subset_left
  · rw [PartialDiffeomorph.trans_target, hΞt, hκs, inter_eq_left]
    rintro ⟨a, b⟩ ⟨ha, -⟩
    have hb : b ∈ κ.source := hκs ▸ mem_univ b
    have hab : Ξ (a, κ b) = (a, b) := (hΞ _).trans (Prod.ext rfl (κ.left_inv hb))
    have hsymm : Ξ.symm (a, b) = (a, κ b) := (congrArg Ξ.symm hab).symm.trans
      (Ξ.left_inv (hΞs ▸ ⟨ha, κ.map_source hb⟩))
    rw [mem_preimage, hsymm]
    exact hball ⟨ha, hκt ▸ κ.map_source hb⟩
  · nth_rw 1 [← hκx]
    exact κ.left_inv (hκs ▸ mem_univ _)
  · rw [PartialDiffeomorph.trans_source, hΞs] at hy
    exact ⟨hy.2.2, by rw [PartialDiffeomorph.coe_trans, Function.comp_apply, hΞ]⟩

end TauCeti
