/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.VectorField.LocalDiffeomorph
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.OpenPartialHomeomorph.Support

/-!
# Vector fields through partial diffeomorphisms

Let `Φ` map an open subset of a Hausdorff manifold onto an open subset of a normed space, as
in a straightening chart. A `C^m` field `W₀` with compact support in the target of `Φ` pulls
back to a `C^m` field on the manifold, provided `Φ` has at least one more derivative. On the
source, the field is `VectorField.mpullback` of `W₀`, and elsewhere it is zero. The analogous
construction for extended charts, possibly with boundary, is `TauCeti.chartField`.

The transplant and its linear-family version work over any nontrivially normed field.
Pushing the field forward along `Φ.symm` gives regularity on the source without a completeness
assumption on either model space.

For a parametrization `Φ : F → M`, a constant vector `v` gives the coordinate field
`dΦ_{Φ⁻¹ x} v` on the target. The field is nonzero for nonzero `v` and is `C^m` when
`m + 1 ≤ n`. Along an affine segment the curve velocity is the coordinate field for its
edge vector.

## Main results

* `PartialDiffeomorph.exists_contMDiff_family_mfderiv_apply_eq`: a jointly `C^m` family of vector
  fields on the target, vanishing outside one compact subset of it, is the image of a jointly `C^m`
  family of vector fields on the manifold.
* `PartialDiffeomorph.exists_contMDiff_mfderiv_apply_eq`: a compactly supported vector field on
  the target of a partial diffeomorphism into a normed space is the image of a vector field on the
  manifold, of the same regularity, vanishing off the image of its support under `Φ.symm`.
* `PartialDiffeomorph.exists_contMDiff_mfderiv_apply_apply_eq`: the same for a compactly supported
  linear family of vector fields. Regularity is required only for each fixed parameter.
* `PartialDiffeomorph.exists_contMDiff_cutoff_transplant`: localize a field near a compact set
  in the target and transplant it while preserving its zeros.
* `PartialDiffeomorph.coordinateVectorField`: the differential applied to a constant vector.
* `PartialDiffeomorph.contMDiffOn_coordinateVectorField`: smoothness of a coordinate field.
-/

public section

open Bundle Function Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace PartialDiffeomorph

noncomputable section CoordinateVectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m : ℕ∞ω}

/-- The coordinate field on the target of a parametrization, obtained by applying the differential
to a constant coordinate vector. -/
def coordinateVectorField (Φ : PartialDiffeomorph 𝓘(ℝ, F) I F M n) (v : F) (x : M) :
    TangentSpace I x :=
  mfderiv 𝓘(ℝ, F) I Φ (Φ.symm x) v

/-- The coordinate field is the differential at the inverse image applied to the direction. -/
theorem coordinateVectorField_def (Φ : PartialDiffeomorph 𝓘(ℝ, F) I F M n) (v : F) (x : M) :
    Φ.coordinateVectorField v x = mfderiv 𝓘(ℝ, F) I Φ (Φ.symm x) v :=
  (rfl)

/-- Coordinate fields add in the coordinate direction. -/
@[simp]
theorem coordinateVectorField_add (Φ : PartialDiffeomorph 𝓘(ℝ, F) I F M n) (v w : F) (x : M) :
    Φ.coordinateVectorField (v + w) x = Φ.coordinateVectorField v x +
      Φ.coordinateVectorField w x :=
  (mfderiv 𝓘(ℝ, F) I Φ (Φ.symm x)).map_add v w

/-- Scaling the coordinate direction scales the coordinate field. -/
@[simp]
theorem coordinateVectorField_smul (Φ : PartialDiffeomorph 𝓘(ℝ, F) I F M n)
    (c : ℝ) (v : F) (x : M) :
    Φ.coordinateVectorField (c • v) x = c • Φ.coordinateVectorField v x :=
  (mfderiv 𝓘(ℝ, F) I Φ (Φ.symm x)).map_smul c v

/-- Negating the coordinate direction negates the coordinate field. -/
@[simp]
theorem coordinateVectorField_neg (Φ : PartialDiffeomorph 𝓘(ℝ, F) I F M n) (v : F) (x : M) :
    Φ.coordinateVectorField (-v) x = -Φ.coordinateVectorField v x :=
  (mfderiv 𝓘(ℝ, F) I Φ (Φ.symm x)).map_neg v

/-- The zero coordinate direction gives the zero field. -/
@[simp]
theorem coordinateVectorField_zero (Φ : PartialDiffeomorph 𝓘(ℝ, F) I F M n) (x : M) :
    Φ.coordinateVectorField 0 x = 0 :=
  (mfderiv 𝓘(ℝ, F) I Φ (Φ.symm x)).map_zero

/-- Coordinate fields subtract in the coordinate direction. -/
@[simp]
theorem coordinateVectorField_sub (Φ : PartialDiffeomorph 𝓘(ℝ, F) I F M n) (v w : F) (x : M) :
    Φ.coordinateVectorField (v - w) x =
      Φ.coordinateVectorField v x - Φ.coordinateVectorField w x :=
  (mfderiv 𝓘(ℝ, F) I Φ (Φ.symm x)).map_sub v w

/-- At each parameter, the coordinate field is the corresponding directional derivative. -/
@[simp]
theorem coordinateVectorField_apply_image (Φ : PartialDiffeomorph 𝓘(ℝ, F) I F M n)
    (v : F) {z : F} (hz : z ∈ Φ.source) :
    Φ.coordinateVectorField v (Φ z) = mfderiv 𝓘(ℝ, F) I Φ z v := by
  exact congrArg (fun z' : F ↦ (mfderiv 𝓘(ℝ, F) I Φ z' v : E)) (Φ.left_inv hz)

/-- Applying the inverse differential to a coordinate field recovers its constant vector. -/
theorem mfderiv_symm_coordinateVectorField
    (Φ : PartialDiffeomorph 𝓘(ℝ, F) I F M n)
    (hn : n ≠ 0) (v : F) {x : M} (hx : x ∈ Φ.target) :
    mfderiv I 𝓘(ℝ, F) Φ.symm x (Φ.coordinateVectorField v x) = v := by
  exact (congrArg (fun y : M ↦ (mfderiv I 𝓘(ℝ, F) Φ.symm y
    (Φ.coordinateVectorField v x) : F)) (Φ.right_inv hx)).symm.trans
      (Φ.mfderiv_symm_apply_mfderiv_apply hn (Φ.map_target hx) v)

/-- A nonzero coordinate direction gives a nonzero field at each target point. -/
theorem coordinateVectorField_ne_zero (Φ : PartialDiffeomorph 𝓘(ℝ, F) I F M n)
    (hn : n ≠ 0) {v : F} (hv : v ≠ 0) {x : M} (hx : x ∈ Φ.target) :
    Φ.coordinateVectorField v x ≠ 0 := by
  intro h
  apply hv
  have h' := Φ.mfderiv_symm_coordinateVectorField hn v hx
  rw [h, map_zero] at h'
  exact h'.symm

/-- The coordinate fields of a `C^(m+1)` parametrization are `C^m` on its target. -/
theorem contMDiffOn_coordinateVectorField [IsManifold I 1 M]
    (Φ : PartialDiffeomorph 𝓘(ℝ, F) I F M n)
    (hmn : m + 1 ≤ n) (v : F) : CMDiff[Φ.target] m (T% (Φ.coordinateVectorField v)) := by
  have h := (Φ.contMDiffOn.contMDiffOn_totalSpaceMk_mfderiv_apply hmn Φ.open_source v).comp
    (Φ.symm.contMDiffOn.of_le (le_self_add.trans hmn)) (fun x hx ↦ Φ.map_target hx)
  refine h.congr fun x hx ↦ ?_
  rw [coordinateVectorField_def]
  -- Every tangent fibre is the model space `E`, so the vector has the same coordinates
  -- when the base point is rewritten by the right-inverse identity.
  exact congrArg (fun y : M ↦ (TotalSpace.mk' E y (mfderiv 𝓘(ℝ, F) I Φ (Φ.symm x) v) :
    TangentBundle I M)) (Φ.right_inv hx).symm

/-- Composing a `C^n` parametrization with an affine segment preserves `C^n` regularity at
parameters whose segment points lie in the source of the parametrization. -/
theorem contMDiffAt_comp_lineMap (Φ : PartialDiffeomorph 𝓘(ℝ, F) I F M n)
    {a b : F} {t : ℝ} (ht : AffineMap.lineMap a b t ∈ Φ.source) :
    ContMDiffAt 𝓘(ℝ) I n (Φ ∘ AffineMap.lineMap a b) t :=
  (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds ht)).comp t
    (contMDiffAt_iff_contDiffAt.mpr (AffineMap.contDiff_lineMap a b).contDiffAt)

/-- The velocity of a parametrized affine segment is the coordinate field of its edge vector. -/
theorem curveVelocity_comp_lineMap (Φ : PartialDiffeomorph 𝓘(ℝ, F) I F M n)
    (hn : n ≠ 0) {a b : F} {t : ℝ} (ht : AffineMap.lineMap a b t ∈ Φ.source) :
    curveVelocity I (Φ ∘ AffineMap.lineMap a b) t =
      Φ.coordinateVectorField (b - a) (Φ (AffineMap.lineMap a b t)) := by
  rw [Φ.coordinateVectorField_apply_image (b - a) ht]
  exact ((Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds ht)).mdifferentiableAt
    hn).curveVelocity_comp_mfderiv AffineMap.hasDerivAt_lineMap

end CoordinateVectorField

section Transplant

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [T2Space M] [IsManifold I 1 M]

/-- **Transplanting a family of vector fields through a partial diffeomorphism.** Let `Φ` be a `C^n`
partial diffeomorphism from a Hausdorff manifold `M` onto an open subset of a normed space `V`, and
let `m + 1 ≤ n`. Let `w p` be vector fields on `V`, indexed by a manifold `P` and jointly `C^m`,
which all vanish outside one compact subset `K` of the target of `Φ`. Then there is a jointly `C^m`
family of vector fields `W p` on `M`, vanishing outside the compact set `Φ.symm '' K`, which `Φ`
carries to `w p`. In other words, `dΦ_x (W p x) = w p (Φ x)` for `x ∈ Φ.source`. -/
theorem exists_contMDiff_family_mfderiv_apply_eq {m : ℕ∞ω} (Φ : PartialDiffeomorph I 𝓘(𝕜, V) M V n)
    (hmn : m + 1 ≤ n) {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP]
    [TopologicalSpace HP] {IP : ModelWithCorners 𝕜 EP HP} [TopologicalSpace P] [ChartedSpace HP P]
    {w : P → V → V} (hw : ContMDiff (IP.prod 𝓘(𝕜, V)) 𝓘(𝕜, V) m (uncurry w))
    {K : Set V} (hK : IsCompact K) (hKt : K ⊆ Φ.target) (hwK : ∀ p, ∀ y ∉ K, w p y = 0) :
    ∃ W : P → (x : M) → TangentSpace I x,
      ContMDiff (IP.prod I) I.tangent m
        (fun z : P × M ↦ (⟨z.2, W z.1 z.2⟩ : TangentBundle I M)) ∧
      (∀ p, ∀ x ∉ Φ.symm '' K, W p x = 0) ∧
      ∀ p, ∀ x ∈ Φ.source, mfderiv I 𝓘(𝕜, V) Φ x (W p x) = w p (Φ x) := by
  classical
  have hn : n ≠ 0 := ne_bot_of_le_ne_bot (by simp) hmn
  have hK' : IsCompact (Φ.symm '' K) :=
    hK.image_of_continuousOn (Φ.symm.contMDiffOn.continuousOn.mono hKt)
  have hKs : Φ.symm '' K ⊆ Φ.source := image_subset_iff.2 fun y hy ↦ Φ.map_target (hKt hy)
  -- The tangent spaces of the normed space `V` are definitionally `V`.
  let w' (p : P) : (y : V) → TangentSpace 𝓘(𝕜, V) y := w p
  let W (p : P) (x : M) : TangentSpace I x :=
    if x ∈ Φ.source then VectorField.mpullback I 𝓘(𝕜, V) Φ (w' p) x else 0
  have hWΦ (p : P) (x : M) (hx : x ∈ Φ.source) :
      mfderiv I 𝓘(𝕜, V) Φ x (W p x) = w p (Φ x) := by
    simp only [W, hx, ↓reduceIte]
    exact (Φ.isLocalDiffeomorphAt I 𝓘(𝕜, V) n hx).mfderiv_mpullback_apply hn (w' p)
  have hWK (p : P) (x : M) (hxK : x ∉ Φ.symm '' K) : W p x = 0 := by
    by_cases hx : x ∈ Φ.source
    · apply (Φ.isInvertible_mfderiv hn hx).injective
      rw [hWΦ p x hx, map_zero]
      exact hwK p _ fun h ↦ hxK ⟨Φ x, h, Φ.left_inv hx⟩
    · simp only [W, hx, ↓reduceIte]
  refine ⟨W, fun z ↦ ?_, hWK, hWΦ⟩
  by_cases hz : z.2 ∈ Φ.source
  · -- Near the source, the field is the differential of the inverse applied to the given family.
    have hsrc : ∀ᶠ y : P × M in 𝓝 z, y.2 ∈ Φ.source :=
      continuous_snd.continuousAt.eventually_mem (Φ.open_source.mem_nhds hz)
    have hΦz : ContMDiffAt (IP.prod I) 𝓘(𝕜, V) m (fun y : P × M ↦ Φ y.2) z :=
      ((Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hz)).of_le
        (le_self_add.trans hmn)).comp z contMDiffAt_snd
    have hsec : ContMDiffAt (IP.prod I) (𝓘(𝕜, V).prod 𝓘(𝕜, V)) m
        (fun y : P × M ↦ TotalSpace.mk' V (E := TangentSpace 𝓘(𝕜, V)) (Φ y.2) (w' y.1 (Φ y.2)))
        z := by
      refine Bundle.contMDiffAt_totalSpace_iff.2 ⟨hΦz, ?_⟩
      simpa [w', comp_def, uncurry] using (hw (z.1, Φ z.2)).comp z (contMDiffAt_fst.prodMk hΦz)
    refine (ContMDiffAt.mfderiv_apply_sectionAlong (b := fun y : P × M ↦ Φ y.2)
      (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source hz))) hsec
      hmn).congr_of_eventuallyEq ?_
    filter_upwards [hsrc] with y hy
    have h : mfderiv 𝓘(𝕜, V) I Φ.symm (Φ y.2) (w' y.1 (Φ y.2)) = W y.1 (Φ.symm (Φ y.2)) :=
      Φ.mfderiv_symm_apply_eq_of_mfderiv_apply_eq hn (hWΦ y.1) (Φ.map_source hy)
    rw [h]
    exact congrArg (fun x ↦ (⟨x, W y.1 x⟩ : TangentBundle I M)) (Φ.left_inv hy).symm
  · -- Outside the source, the family agrees locally with the zero section.
    refine (((Bundle.contMDiff_zeroSection 𝕜 (TangentSpace I : M → Type _)).comp
      contMDiff_snd) z).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually_mem
      (hK'.isClosed.isOpen_compl.mem_nhds fun h ↦ hz (hKs h))] with y hy
    rw [hWK y.1 y.2 hy]
    -- `Bundle.zeroSection` is by definition the section `x ↦ ⟨x, 0⟩`.
    rfl

/-- **Transplanting a vector field through a partial diffeomorphism.** Let `Φ` be a `C^n` partial
diffeomorphism from a Hausdorff manifold `M` onto an open subset of a normed space `V`.
Let `W₀` be a `C^m` vector field on `V` with compact support in the target of `Φ`, where
`m + 1 ≤ n`. Then there is a `C^m` vector field `W` on `M`, vanishing outside the compact set
`Φ.symm '' tsupport W₀`, which `Φ` carries to `W₀`. In other words, `dΦ_x (W x) = W₀ (Φ x)`
for `x ∈ Φ.source`. -/
theorem exists_contMDiff_mfderiv_apply_eq {m : ℕ∞ω} (Φ : PartialDiffeomorph I 𝓘(𝕜, V) M V n)
    (hmn : m + 1 ≤ n) {W₀ : V → V} (hW₀ : ContDiff 𝕜 m W₀) (hc : HasCompactSupport W₀)
    (hsupp : tsupport W₀ ⊆ Φ.target) :
    ∃ W : (x : M) → TangentSpace I x,
      CMDiff m (fun x ↦ (⟨x, W x⟩ : TangentBundle I M)) ∧
        (∀ x ∉ Φ.symm '' tsupport W₀, W x = 0) ∧
        ∀ x ∈ Φ.source, mfderiv I 𝓘(𝕜, V) Φ x (W x) = W₀ (Φ x) := by
  -- The field is a member of a constant family.
  obtain ⟨W, hW, hWK, hWΦ⟩ := Φ.exists_contMDiff_family_mfderiv_apply_eq (IP := 𝓘(𝕜)) hmn
    (w := fun _ : 𝕜 ↦ W₀) (hW₀.contMDiff.comp contMDiff_snd) hc hsupp
    fun _ _ hy ↦ image_eq_zero_of_notMem_tsupport hy
  exact ⟨W 0, hW.comp (contMDiff_const.prodMk contMDiff_id), hWK 0, hWΦ 0⟩

/-- **Transplanting a linear family of vector fields through a partial diffeomorphism.** Let `Φ` be
a `C^n` partial diffeomorphism from a Hausdorff manifold `M` onto an open subset of a normed space
`V`. Let `F` be a module with a topology. Suppose `Z : V → (F →L[𝕜] V)` has compact support in
the target of `Φ` and each field `z ↦ Z z w` is `C^m`, with `m + 1 ≤ n`. Then there is a family
`W x : F →L[𝕜] T_x M` such that every `x ↦ W x w` is a `C^m` vector field on `M` which `Φ` carries
to `z ↦ Z z w`. The family `W` vanishes outside the compact set `Φ.symm '' tsupport Z`. On the
source of `Φ` it is `W x = (dΦ_x)⁻¹ ∘ Z (Φ x)`. -/
theorem exists_contMDiff_mfderiv_apply_apply_eq {m : ℕ∞ω} (Φ : PartialDiffeomorph I 𝓘(𝕜, V) M V n)
    (hmn : m + 1 ≤ n) {F : Type*} [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]
    {Z : V → F →L[𝕜] V} (hZ : ∀ w, ContDiff 𝕜 m (fun z ↦ Z z w)) (hc : HasCompactSupport Z)
    (hsupp : tsupport Z ⊆ Φ.target) :
    ∃ W : (x : M) → F →L[𝕜] TangentSpace I x,
      (∀ w : F, CMDiff m (fun x ↦ (⟨x, W x w⟩ : TangentBundle I M))) ∧
      (∀ x ∈ Φ.source, ∀ w : F, mfderiv I 𝓘(𝕜, V) Φ x (W x w) = Z (Φ x) w) ∧
      ∀ x ∉ Φ.symm '' tsupport Z, W x = 0 := by
  classical
  have hn : n ≠ 0 := ne_bot_of_le_ne_bot (by simp) hmn
  set W : (x : M) → F →L[𝕜] TangentSpace I x := fun x ↦
    if x ∈ Φ.source then
      ((mfderiv I 𝓘(𝕜, V) Φ x).inverse : V →L[𝕜] TangentSpace I x).comp (Z (Φ x))
    else 0 with hWdef
  have hWΦ (x : M) (hx : x ∈ Φ.source) (w : F) : mfderiv I 𝓘(𝕜, V) Φ x (W x w) = Z (Φ x) w := by
    -- Evaluating the composite at `w` gives the inverse differential applied to `Z (Φ x) w`.
    simp only [hWdef, hx, ↓reduceIte]
    exact (Φ.isInvertible_mfderiv hn hx).self_apply_inverse _
  have hK : Φ.symm '' tsupport Z ⊆ Φ.source := image_subset_iff.2 fun z hz ↦ Φ.map_target (hsupp hz)
  refine ⟨W, fun w ↦ ?_, hWΦ, fun x hx ↦ ?_⟩
  · -- For each `w`, `x ↦ W x w` is the transplant of the field `z ↦ Z z w` through `Φ`, which is
    -- determined on the source by injectivity of `dΦ_x` and vanishes off it.
    have hts : tsupport (fun z ↦ Z z w) ⊆ tsupport Z :=
      tsupport_comp_subset (g := fun L : F →L[𝕜] V ↦ L w) (by simp) Z
    obtain ⟨W', hW', hW'0, hW'Φ⟩ := Φ.exists_contMDiff_mfderiv_apply_eq hmn
      (hZ w) (hc.comp_left (g := fun L : F →L[𝕜] V ↦ L w) (by simp))
      (hts.trans hsupp)
    have hWW' (x : M) : W x w = W' x := by
      by_cases hx : x ∈ Φ.source
      · exact (Φ.isInvertible_mfderiv hn hx).injective (by rw [hWΦ x hx, hW'Φ x hx])
      · have hx' : x ∉ Φ.symm '' tsupport (fun z ↦ Z z w) := fun h ↦ hx (hK (image_mono hts h))
        simp only [hWdef, hx, ↓reduceIte, hW'0 x hx', zero_apply]
    simpa only [hWW'] using hW'
  · by_cases hxs : x ∈ Φ.source
    · -- At a point of the source outside `Φ.symm '' tsupport Z`, the family `Z` vanishes at `Φ x`.
      have hZx : Z (Φ x) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hx ⟨Φ x, h, Φ.left_inv hxs⟩
      simp only [hWdef, hxs, ↓reduceIte, hZx]
      exact ContinuousLinearMap.comp_zero _
    · simp only [hWdef, hxs, ↓reduceIte]

end Transplant

section Cutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [T2Space M] [IsManifold I 1 M]

/-- **Cut off and transplant a vector field in a chart.** Let `K` be a compact subset of the
target of a partial diffeomorphism `Φ` from a Hausdorff manifold into a finite-dimensional
real normed space and let `U` be a neighbourhood of `K`. A field `Z` of class `C^m`
on the part of the chart inside `interior U` can be multiplied by a smooth cutoff `χ`, equal to
one near `K`, and transplanted to a `C^m` field `W` on the manifold. The field `W` preserves all
zeros of `Z` in the chart and vanishes off a compact subset of `Φ.symm '' U`. The order `m` may
be finite or smooth, provided `Φ` has at least one more derivative. -/
theorem exists_contMDiff_cutoff_transplant {m : ℕ∞} (Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V n)
    (hmn : (m : ℕ∞ω) + 1 ≤ n) {K U : Set V} (hK : IsCompact K)
    (hKU : K ⊆ Φ.target ∩ interior U) {Z : V → V}
    (hZ : ContDiffOn ℝ m Z (Φ.target ∩ interior U)) :
    ∃ χ : V → ℝ, ContDiff ℝ ∞ χ ∧ range χ ⊆ Icc 0 1 ∧ K ⊆ interior (χ ⁻¹' {1}) ∧
      HasCompactSupport χ ∧ tsupport χ ⊆ Φ.target ∩ interior U ∧
      ∃ W : (x : M) → TangentSpace I x,
        CMDiff m (fun x ↦ (⟨x, W x⟩ : TangentBundle I M)) ∧
        (∀ y ∈ Φ.source, mfderiv I 𝓘(ℝ, V) Φ y (W y) = χ (Φ y) • Z (Φ y)) ∧
        (∀ y ∈ Φ.target, Z y = 0 → W (Φ.symm y) = 0) ∧
        ∃ L ⊆ Φ.symm '' U, IsCompact L ∧ ∀ x ∉ L, W x = 0 := by
  have hU := Φ.open_target.inter (isOpen_interior (s := U))
  obtain ⟨χ, hχ, hr, hχ1, hχc, hχU⟩ := hK.exists_contDiff_cutoff hU hKU
  refine ⟨χ, hχ, hr, hχ1, hχc, hχU, ?_⟩
  have hn : n ≠ 0 := ne_bot_of_le_ne_bot (by simp) hmn
  set W₀ : V → V := fun z ↦ χ z • Z z
  have hs : tsupport W₀ ⊆ Φ.target ∩ interior U := (tsupport_smul_subset_left χ Z).trans hχU
  have ht : tsupport W₀ ⊆ Φ.target := hs.trans inter_subset_left
  obtain ⟨W, hW, hWK, hWΦ⟩ := Φ.exists_contMDiff_mfderiv_apply_eq (W₀ := W₀) hmn
    (hZ.contDiff_smul_of_tsupport_subset hU (hχ.of_le (by simp)).contDiffOn hχU)
    hχc.smul_right ht
  refine ⟨W, hW, hWΦ, fun y hy hz ↦ ?_, Φ.symm '' tsupport W₀,
    image_mono (hs.trans (inter_subset_right.trans interior_subset)),
    Φ.toOpenPartialHomeomorph.isCompact_symm_image_tsupport_of_hasCompactSupport
      (g := W₀) hχc.smul_right ht, hWK⟩
  have hzero : W₀ y = 0 := by simp [W₀, hz]
  rw [← Φ.mfderiv_symm_apply_eq_of_mfderiv_apply_eq hn (Y := W₀) hWΦ hy, hzero]
  exact map_zero (mfderiv 𝓘(ℝ, V) I Φ.symm y)

end Cutoff

end PartialDiffeomorph
