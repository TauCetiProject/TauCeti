/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Geometry.Manifold.ContMDiffMap.Chart.AddCircle
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Restriction
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Tangent
public import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Symmetric
public import TauCeti.Geometry.Manifold.VectorBundle.Section.FiniteAtlas

/-!
# Checks of the finite-atlas `C^k` seminorms of sections over the circle

A smooth section of a vector bundle has, in a finite chart-frame atlas with compact coordinate
pieces, the finite-atlas `C^k` seminorm `ContMDiffSection.finiteAtlasSeminorm`: the largest
coordinate derivative, of order at most `k`, of its frame coordinates
(`Bundle.Trivialization.frameCoordinates`) over the pieces. For a function on the circle
`ℝ / 2πℤ`, read in the charts of the circle, the function model computes the same quantity
(`ContMDiffMap.finiteAtlasSeminorm`); for `sin θ` it is `1` for every `k`
(`TauCeti.Examples.SinCircle.finiteAtlasSeminorm_sinCircle`). This file computes the section model
for `sin θ` as a section of the trivial line bundle and for the symmetric two-tensor
`sin θ · dθ²`, a section of `Sym²(T*S¹)`, and finds the same values.

* **The trivial line bundle.** Every trivialization in the atlas of the trivial bundle is the
  identity, so on every open set of the circle the frame coordinates of the section `sin θ`
  (`TauCeti.Examples.SinCircle.sinSection`) are the function `sin θ` itself
  (`TauCeti.Examples.SinCircle.frameCoordinates_sinSection`). So, for every finite atlas whose
  compact pieces cover the circle, the largest derivative seminorm of order `m` over the pieces is
  `1` for every `m` (`TauCeti.Examples.SinCircle.iSup_chartDerivativeSeminorm_sinSection`), and
  the finite-atlas `C^k` norm is `1` for every `k`
  (`TauCeti.Examples.SinCircle.finiteAtlasSeminorm_sinSection`).
* **The tensor `sin θ · dθ²`.** The charts of the circle differ near each point by translations,
  so the trivializations of its tangent bundle are the identity of the tangent line `ℝ`
  (`AddCircle.symmL_trivializationAt_tangent`), and so are the induced trivializations of
  `Sym²(T*S¹)` (`TauCeti.Examples.SinCircle.symmetricBilinearMaps_trivializationAt_tangent_snd`).
  Hence the frame coordinates of `sin θ · dθ²` (`TauCeti.Examples.SinCircle.sinTensor`) are
  `sin θ` times the form `(v, w) ↦ v w` (`TauCeti.Examples.SinCircle.mulForm`), whose norm is `1`
  (`TauCeti.Examples.SinCircle.frameCoordinates_sinTensor`). The comparison of the section with
  its coefficient `sin θ` is the identity, not a rescaling: the coordinate derivatives have the
  norms of the derivatives of `sin`
  (`TauCeti.Examples.SinCircle.norm_chartIteratedFDeriv_sinTensorMap`), and the derivative
  seminorms and the finite-atlas `C^k` norm of `sin θ · dθ²` are again `1`
  (`TauCeti.Examples.SinCircle.iSup_chartDerivativeSeminorm_sinTensor`,
  `TauCeti.Examples.SinCircle.finiteAtlasSeminorm_sinTensor`).
-/

public section

open Set Bundle Real TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti.Examples.SinCircle

/-- The period `2π` of the circle `ℝ / 2πℤ` is positive. -/
local instance : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-! ### Sections whose frame coordinates have the derivatives of `sin` -/

section Generic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : AddCircle (2 * π) → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ)] {ι : Type*}
  (e : ι → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens (AddCircle (2 * π))) (hU : ∀ i, (U i : Set (AddCircle (2 * π))) ⊆ (e i).baseSet)
  (c : ∀ i, U i) (K : ∀ i, Compacts (extChartAt 𝓘(ℝ) (c i)).target) {s : Cₛ^∞⟮𝓘(ℝ); F, V⟯}

/-- For a section whose frame coordinates have, in every chart of the atlas, the coordinate
derivatives of `sin`, the largest derivative seminorm of order `m` over a covering atlas is `1`. -/
private theorem iSup_chartDerivativeSeminorm_eq_one [Finite ι]
    (hK : ∀ y : AddCircle (2 * π), ∃ i, ∃ hyU : y ∈ U i,
      ∃ hy : (⟨y, hyU⟩ : U i) ∈ (extChartAt 𝓘(ℝ) (c i)).source,
        (⟨extChartAt 𝓘(ℝ) (c i) ⟨y, hyU⟩, (extChartAt 𝓘(ℝ) (c i)).map_source hy⟩ :
          (extChartAt 𝓘(ℝ) (c i)).target) ∈ K i)
    (hs : ∀ i m (z : (extChartAt 𝓘(ℝ) (c i)).target),
      ‖ContMDiffMap.chartIteratedFDeriv ((e i).frameCoordinates (hU i) s) (c i) m
        (by exact_mod_cast le_top) z‖ = |iteratedDeriv m sin z|) (m : ℕ) :
    ⨆ i, (e i).chartDerivativeSeminorm (hU i) (c i) (K i) m (by exact_mod_cast le_top) s = 1 := by
  -- The point of the circle where the derivative of order `m` of `sin` has absolute value `1`.
  obtain ⟨i, hyU, hy, hyK⟩ := hK (if Even m then ((π / 2 : ℝ) : AddCircle (2 * π)) else 0)
  have : Nonempty ι := ⟨i⟩
  refine le_antisymm (ciSup_le fun i ↦ ((e i).chartDerivativeSeminorm_le_iff (hU i) (c i) (K i) m
    _ s zero_le_one).2 fun z _ ↦ (hs i m z).trans_le (abs_iteratedDeriv_sin_le_one m z)) ?_
  refine le_ciSup_of_le (Set.finite_range _).bddAbove i ?_
  -- The chart coordinate `z` of that point lies in `K i`, and is a lift of the point.
  set z : (extChartAt 𝓘(ℝ) (c i)).target := ⟨_, (extChartAt 𝓘(ℝ) (c i)).map_source hy⟩
  have hz : ((z : ℝ) : AddCircle (2 * π)) =
      if Even m then ((π / 2 : ℝ) : AddCircle (2 * π)) else 0 := by
    rw [← AddCircle.extChartAt_symm_apply (c i : AddCircle (2 * π))
        ((U i).extChartAt_target_subset (c i) z.property),
      ← (U i).coe_extChartAt_symm_apply (c i) z.property, (extChartAt 𝓘(ℝ) (c i)).left_inv hy]
  rw [Bundle.Trivialization.chartDerivativeSeminorm_apply, ← abs_iteratedDeriv_sin_eq_one m hz,
    ← hs i m z]
  exact ContinuousMap.norm_coe_le_norm
    ((ContMDiffMap.chartIteratedFDeriv ((e i).frameCoordinates (hU i) s) (c i) m _).restrict
      (K i : Set _)) ⟨z, hyK⟩

/-- For a section whose frame coordinates have, in every chart of the atlas, the coordinate
derivatives of `sin`, the finite-atlas `C^k` norm over a covering atlas is `1`. -/
private theorem finiteAtlasSeminorm_eq_one [Fintype ι]
    (hK : ∀ y : AddCircle (2 * π), ∃ i, ∃ hyU : y ∈ U i,
      ∃ hy : (⟨y, hyU⟩ : U i) ∈ (extChartAt 𝓘(ℝ) (c i)).source,
        (⟨extChartAt 𝓘(ℝ) (c i) ⟨y, hyU⟩, (extChartAt 𝓘(ℝ) (c i)).map_source hy⟩ :
          (extChartAt 𝓘(ℝ) (c i)).target) ∈ K i)
    (hs : ∀ i m (z : (extChartAt 𝓘(ℝ) (c i)).target),
      ‖ContMDiffMap.chartIteratedFDeriv ((e i).frameCoordinates (hU i) s) (c i) m
        (by exact_mod_cast le_top) z‖ = |iteratedDeriv m sin z|) (k : ℕ) :
    ContMDiffSection.finiteAtlasSeminorm e U hU c K k (by exact_mod_cast le_top) s = 1 := by
  refine le_antisymm ((ContMDiffSection.finiteAtlasSeminorm_le_iff e U hU c K k _ _
    zero_le_one).2 fun i m _ z _ ↦ (hs i m z).trans_le (abs_iteratedDeriv_sin_le_one m z)) ?_
  obtain ⟨i₀, -⟩ := hK 0
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i ↦
    (e i).chartDerivativeSeminorm (hU i) (c i) (K i) 0 (by exact_mod_cast le_top) s)
  rw [← iSup_chartDerivativeSeminorm_eq_one e U hU c K hK hs 0, ← hi]
  exact ContMDiffSection.chartDerivativeSeminorm_le_finiteAtlasSeminorm e U hU c K k _ i
    (Nat.zero_le k) s

end Generic

/-! ### `sin θ` as a section of the trivial line bundle -/

/-- The function `sin θ` on the circle `ℝ / 2πℤ`, as a smooth section of the trivial line bundle. -/
noncomputable def sinSection : Cₛ^∞⟮𝓘(ℝ); ℝ, Bundle.Trivial (AddCircle (2 * π)) ℝ⟯ :=
  ⟨fun x ↦ sinCircle x,
    fun x ↦ (contMDiffAt_section_iff x).2 (by simpa using sinCircle.contMDiff x)⟩

/-- `sin θ` as a section of the trivial line bundle has the values of `sin θ`. -/
@[simp]
theorem sinSection_apply (x : AddCircle (2 * π)) : sinSection x = sinCircle x :=
  (rfl)

/-- In every trivialization of the trivial line bundle, on every open set of the circle, the frame
coordinates of `sin θ` are `sin θ` itself: the section model and the function model of `sin θ`
agree, with no rescaling. -/
theorem frameCoordinates_sinSection
    (e : Trivialization ℝ (π ℝ (Bundle.Trivial (AddCircle (2 * π)) ℝ))) [MemTrivializationAtlas e]
    {U : Opens (AddCircle (2 * π))} (hU : (U : Set (AddCircle (2 * π))) ⊆ e.baseSet) :
    e.frameCoordinates hU sinSection = ContMDiffMap.restrict sinCircle U := by
  obtain rfl := Bundle.Trivial.eq_trivialization _ _ e
  ext x
  simp [Bundle.Trivialization.frameCoordinates_apply]

/-- The coordinate derivatives of the frame coordinates of `sin θ`, in a chart of an open set of the
circle, are the derivatives of `sin`. -/
theorem norm_chartIteratedFDeriv_frameCoordinates_sinSection
    (e : Trivialization ℝ (π ℝ (Bundle.Trivial (AddCircle (2 * π)) ℝ))) [MemTrivializationAtlas e]
    {U : Opens (AddCircle (2 * π))} (hU : (U : Set (AddCircle (2 * π))) ⊆ e.baseSet) (x : U)
    (m : ℕ) (z : (extChartAt 𝓘(ℝ) x).target) :
    ‖ContMDiffMap.chartIteratedFDeriv (e.frameCoordinates hU sinSection) x m
        (by exact_mod_cast le_top) z‖ = |iteratedDeriv m sin z| := by
  rw [frameCoordinates_sinSection, ContMDiffMap.chartIteratedFDeriv_restrict_apply,
    norm_chartIteratedFDeriv_sinCircle]

/-- **Each derivative seminorm of the section `sin θ` over a covering atlas is `1`.** For a finite
chart-frame atlas of the trivial line bundle over the circle whose compact pieces `K i` cover it,
the largest frame-coordinate derivative of order `m` of `sin θ` over the pieces is `1`, for every
`m`, as in the function model (`TauCeti.Examples.SinCircle.iSup_chartDerivativeSeminorm_sinCircle`).
-/
theorem iSup_chartDerivativeSeminorm_sinSection {ι : Type*} [Finite ι]
    (e : ι → Trivialization ℝ (π ℝ (Bundle.Trivial (AddCircle (2 * π)) ℝ)))
    [∀ i, MemTrivializationAtlas (e i)] (U : ι → Opens (AddCircle (2 * π)))
    (hU : ∀ i, (U i : Set (AddCircle (2 * π))) ⊆ (e i).baseSet) (c : ∀ i, U i)
    (K : ∀ i, Compacts (extChartAt 𝓘(ℝ) (c i)).target)
    (hK : ∀ y : AddCircle (2 * π), ∃ i, ∃ hyU : y ∈ U i,
      ∃ hy : (⟨y, hyU⟩ : U i) ∈ (extChartAt 𝓘(ℝ) (c i)).source,
        (⟨extChartAt 𝓘(ℝ) (c i) ⟨y, hyU⟩, (extChartAt 𝓘(ℝ) (c i)).map_source hy⟩ :
          (extChartAt 𝓘(ℝ) (c i)).target) ∈ K i) (m : ℕ) :
    ⨆ i, (e i).chartDerivativeSeminorm (hU i) (c i) (K i) m (by exact_mod_cast le_top)
      sinSection = 1 :=
  iSup_chartDerivativeSeminorm_eq_one e U hU c K hK
    (fun i ↦ norm_chartIteratedFDeriv_frameCoordinates_sinSection (e i) (hU i) (c i)) m

/-- **The finite-atlas `C^k` norm of the section `sin θ` is `1`**, for every finite chart-frame
atlas of the trivial line bundle over the circle whose compact pieces cover it, and every `k`, as in
the function model (`TauCeti.Examples.SinCircle.finiteAtlasSeminorm_sinCircle`). -/
theorem finiteAtlasSeminorm_sinSection {ι : Type*} [Fintype ι]
    (e : ι → Trivialization ℝ (π ℝ (Bundle.Trivial (AddCircle (2 * π)) ℝ)))
    [∀ i, MemTrivializationAtlas (e i)] (U : ι → Opens (AddCircle (2 * π)))
    (hU : ∀ i, (U i : Set (AddCircle (2 * π))) ⊆ (e i).baseSet) (c : ∀ i, U i)
    (K : ∀ i, Compacts (extChartAt 𝓘(ℝ) (c i)).target)
    (hK : ∀ y : AddCircle (2 * π), ∃ i, ∃ hyU : y ∈ U i,
      ∃ hy : (⟨y, hyU⟩ : U i) ∈ (extChartAt 𝓘(ℝ) (c i)).source,
        (⟨extChartAt 𝓘(ℝ) (c i) ⟨y, hyU⟩, (extChartAt 𝓘(ℝ) (c i)).map_source hy⟩ :
          (extChartAt 𝓘(ℝ) (c i)).target) ∈ K i) (k : ℕ) :
    ContMDiffSection.finiteAtlasSeminorm e U hU c K k (by exact_mod_cast le_top) sinSection = 1 :=
  finiteAtlasSeminorm_eq_one e U hU c K hK
    (fun i ↦ norm_chartIteratedFDeriv_frameCoordinates_sinSection (e i) (hU i) (c i)) k

/-! ### The tensor `sin θ · dθ²` -/

/-- The symmetric bilinear form `(v, w) ↦ v w` on the line `ℝ`: the coordinate expression of
`dθ²`. -/
noncomputable def mulForm : TauCeti.symmetricBilinearMaps ℝ ℝ ℝ :=
  ⟨ContinuousLinearMap.mul ℝ ℝ, by simp [mul_comm]⟩

/-- The form `(v, w) ↦ v w` takes the value `v w`. -/
@[simp]
theorem mulForm_apply (v w : ℝ) : (mulForm : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) v w = v * w :=
  (rfl)

/-- The form `(v, w) ↦ v w` has norm `1`. -/
theorem norm_mulForm : ‖mulForm‖ = 1 :=
  ContinuousLinearMap.opNorm_mul ℝ ℝ

/-- Multiplication of the form `dθ²` by a real number. -/
noncomputable def smulMulForm : ℝ →L[ℝ] TauCeti.symmetricBilinearMaps ℝ ℝ ℝ :=
  ContinuousLinearMap.toSpanSingleton ℝ mulForm

/-- Multiplication of `dθ²` by a real number multiplies its norm by the absolute value. -/
theorem norm_smulMulForm (t : ℝ) : ‖smulMulForm t‖ = |t| := by
  rw [smulMulForm, ContinuousLinearMap.toSpanSingleton_apply, norm_smul, norm_mulForm, mul_one,
    Real.norm_eq_abs]

/-- In the trivialization of `Sym²(T*S¹)` induced by the trivialization of the tangent bundle of the
circle at any point, a symmetric bilinear form on a tangent line `ℝ` in the base set is its own
coordinate expression: these trivializations do not rescale `dθ²`. -/
theorem symmetricBilinearMaps_trivializationAt_tangent_snd {x y : AddCircle (2 * π)}
    (hy : y ∈ (chartAt ℝ x).source)
    (β : TauCeti.symmetricBilinearMaps ℝ (TangentSpace 𝓘(ℝ) y) ℝ) :
    ((trivializationAt ℝ (TangentSpace 𝓘(ℝ)) x).symmetricBilinearMaps ℝ ℝ ⟨y, β⟩).2 = β := by
  have hv (v : ℝ) : (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) x).symmL ℝ y v = v :=
    DFunLike.congr_fun (AddCircle.symmL_trivializationAt_tangent hy) v
  rw [Bundle.Trivialization.symmetricBilinearMaps_apply]
  refine Subtype.ext (ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_)
  dsimp only
  rw [ContinuousLinearMap.symmetricBilinearMapsComp_apply, hv, hv]
  rfl

/-- The tensor `sin θ · dθ²` on the circle, read in the coordinate `θ`, as a smooth map to the
symmetric bilinear forms on `ℝ`. -/
noncomputable def sinTensorMap :
    C^∞⟮𝓘(ℝ), AddCircle (2 * π); 𝓘(ℝ, TauCeti.symmetricBilinearMaps ℝ ℝ ℝ),
      TauCeti.symmetricBilinearMaps ℝ ℝ ℝ⟯ :=
  ⟨fun x ↦ smulMulForm (sinCircle x), smulMulForm.contMDiff.comp sinCircle.contMDiff⟩

/-- The tensor `sin θ · dθ²` read in the coordinate `θ` is `sin θ` times `dθ²`. -/
@[simp]
theorem sinTensorMap_apply (x : AddCircle (2 * π)) : sinTensorMap x = smulMulForm (sinCircle x) :=
  (rfl)

/-- The tensor `sin θ · dθ²` on the circle, a smooth section of `Sym²(T*S¹)`. -/
noncomputable def sinTensor :
    Cₛ^∞⟮𝓘(ℝ); TauCeti.symmetricBilinearMaps ℝ ℝ ℝ,
      fun x : AddCircle (2 * π) ↦ TauCeti.symmetricBilinearMaps ℝ (TangentSpace 𝓘(ℝ) x) ℝ⟯ :=
  ⟨fun x ↦ sinTensorMap x, fun x ↦ (contMDiffAt_section_iff x).2 <|
    (sinTensorMap.contMDiff x).congr_of_eventuallyEq <| by
      filter_upwards [(chartAt ℝ x).open_source.mem_nhds (mem_chart_source ℝ x)] with y hy
      rw [TauCeti.trivializationAt_symmetricBilinearMaps]
      exact symmetricBilinearMaps_trivializationAt_tangent_snd hy _⟩

/-- The tensor `sin θ · dθ²` is `sin θ` times `dθ²`. -/
@[simp]
theorem sinTensor_apply (x : AddCircle (2 * π)) : sinTensor x = sinTensorMap x :=
  (rfl)

/-- In the trivialization of `Sym²(T*S¹)` induced by the tangent bundle at any point `b`, on every
open set of its base set, the frame coordinates of `sin θ · dθ²` are `sin θ · dθ²` read in the
coordinate `θ`: the comparison of the two models is the identity, not a rescaling. -/
theorem frameCoordinates_sinTensor (b : AddCircle (2 * π)) {U : Opens (AddCircle (2 * π))}
    (hU : (U : Set (AddCircle (2 * π))) ⊆
      ((trivializationAt ℝ (TangentSpace 𝓘(ℝ)) b).symmetricBilinearMaps ℝ ℝ).baseSet) :
    ((trivializationAt ℝ (TangentSpace 𝓘(ℝ)) b).symmetricBilinearMaps ℝ ℝ).frameCoordinates hU
      sinTensor = ContMDiffMap.restrict sinTensorMap U := by
  ext x
  rw [Bundle.Trivialization.frameCoordinates_apply, ContMDiffMap.restrict_apply,
    symmetricBilinearMaps_trivializationAt_tangent_snd (by simpa using hU x.property)]
  rfl

/-- The coordinate derivatives of `sin θ · dθ²` read in the coordinate `θ` have the norms of the
derivatives of `sin`, since `dθ²` has norm `1`. -/
theorem norm_chartIteratedFDeriv_sinTensorMap (x : AddCircle (2 * π)) (m : ℕ)
    (z : (extChartAt 𝓘(ℝ) x).target) :
    ‖ContMDiffMap.chartIteratedFDeriv sinTensorMap x m (by exact_mod_cast le_top) z‖ =
      |iteratedDeriv m sin z| := by
  -- Multiplying `dθ²` by a real number is a linear isometry.
  let L : ℝ →ₗᵢ[ℝ] TauCeti.symmetricBilinearMaps ℝ ℝ ℝ :=
    { toLinearMap := smulMulForm.toLinearMap
      norm_map' := fun t ↦ (norm_smulMulForm t).trans (Real.norm_eq_abs t).symm }
  have hL : sinTensorMap ∘ ((↑) : ℝ → AddCircle (2 * π)) = L ∘ sin := funext fun t ↦ by
    simp only [Function.comp_apply, sinTensorMap_apply, sinCircle_coe]
    rfl
  rw [ContMDiffMap.chartIteratedFDeriv_addCircle_apply, hL,
    L.norm_iteratedFDeriv_comp_left (contDiff_sin.contDiffAt (n := ⊤)) (by exact_mod_cast le_top),
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]

/-- **Each derivative seminorm of `sin θ · dθ²` over a covering atlas is `1`.** For finitely many
trivializations of `Sym²(T*S¹)` induced by the tangent bundle, with compact chart pieces `K i`
covering the circle, the largest frame-coordinate derivative of order `m` of `sin θ · dθ²` over
the pieces is `1`, for every `m`: the coefficient seminorms of `sin θ` itself. -/
theorem iSup_chartDerivativeSeminorm_sinTensor {ι : Type*} [Finite ι] (b : ι → AddCircle (2 * π))
    (U : ι → Opens (AddCircle (2 * π)))
    (hU : ∀ i, (U i : Set (AddCircle (2 * π))) ⊆
      ((trivializationAt ℝ (TangentSpace 𝓘(ℝ)) (b i)).symmetricBilinearMaps ℝ ℝ).baseSet)
    (c : ∀ i, U i) (K : ∀ i, Compacts (extChartAt 𝓘(ℝ) (c i)).target)
    (hK : ∀ y : AddCircle (2 * π), ∃ i, ∃ hyU : y ∈ U i,
      ∃ hy : (⟨y, hyU⟩ : U i) ∈ (extChartAt 𝓘(ℝ) (c i)).source,
        (⟨extChartAt 𝓘(ℝ) (c i) ⟨y, hyU⟩, (extChartAt 𝓘(ℝ) (c i)).map_source hy⟩ :
          (extChartAt 𝓘(ℝ) (c i)).target) ∈ K i) (m : ℕ) :
    ⨆ i, Bundle.Trivialization.chartDerivativeSeminorm
      ((trivializationAt ℝ (TangentSpace 𝓘(ℝ)) (b i)).symmetricBilinearMaps ℝ ℝ) (hU i) (c i) (K i)
      m (by exact_mod_cast le_top) sinTensor = 1 :=
  iSup_chartDerivativeSeminorm_eq_one _ U hU c K hK (fun i m z ↦ by
    rw [frameCoordinates_sinTensor, ContMDiffMap.chartIteratedFDeriv_restrict_apply,
      norm_chartIteratedFDeriv_sinTensorMap]) m

/-- **The finite-atlas `C^k` norm of `sin θ · dθ²` is `1`**, for finitely many trivializations of
`Sym²(T*S¹)` induced by the tangent bundle, with compact chart pieces covering the circle, and every
`k`: the value of the finite-atlas norm of `sin θ` in both the function and the section model. -/
theorem finiteAtlasSeminorm_sinTensor {ι : Type*} [Fintype ι] (b : ι → AddCircle (2 * π))
    (U : ι → Opens (AddCircle (2 * π)))
    (hU : ∀ i, (U i : Set (AddCircle (2 * π))) ⊆
      ((trivializationAt ℝ (TangentSpace 𝓘(ℝ)) (b i)).symmetricBilinearMaps ℝ ℝ).baseSet)
    (c : ∀ i, U i) (K : ∀ i, Compacts (extChartAt 𝓘(ℝ) (c i)).target)
    (hK : ∀ y : AddCircle (2 * π), ∃ i, ∃ hyU : y ∈ U i,
      ∃ hy : (⟨y, hyU⟩ : U i) ∈ (extChartAt 𝓘(ℝ) (c i)).source,
        (⟨extChartAt 𝓘(ℝ) (c i) ⟨y, hyU⟩, (extChartAt 𝓘(ℝ) (c i)).map_source hy⟩ :
          (extChartAt 𝓘(ℝ) (c i)).target) ∈ K i) (k : ℕ) :
    ContMDiffSection.finiteAtlasSeminorm
      (fun i ↦ (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) (b i)).symmetricBilinearMaps ℝ ℝ) U hU c K k
      (by exact_mod_cast le_top) sinTensor = 1 :=
  finiteAtlasSeminorm_eq_one _ U hU c K hK (fun i m z ↦ by
    rw [frameCoordinates_sinTensor, ContMDiffMap.chartIteratedFDeriv_restrict_apply,
      norm_chartIteratedFDeriv_sinTensorMap]) k

end TauCeti.Examples.SinCircle
