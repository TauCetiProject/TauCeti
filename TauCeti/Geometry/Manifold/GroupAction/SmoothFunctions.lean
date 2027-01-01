/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
public import TauCeti.RepresentationTheory.FunLeft
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.RepresentationTheory.Stabilizer

/-!
# The representation of a group on smooth functions

Let a group `G` act on a manifold `M` by `C^n` maps. Then `G` acts linearly on the `C^n` maps
`f : M → F` into a normed space by translating the argument, `(g • f) x = f (g⁻¹ • x)`; this is
the representation `TauCeti.smoothFunctionRep`, the restriction to `C^n` maps of the translation
representation `Representation.funLeft` on all functions. Its invariant vectors are the `C^n` maps
constant on orbits, and restricting it to a subgroup gives the representation of the subgroup.
The smooth functions on an orbit space are identified with its invariant vectors in
`TauCeti.Geometry.Manifold.Quotient.SmoothFunctions`.

## Main definitions and results

* `TauCeti.smoothFunctionRep`: the representation `(g • f) x = f (g⁻¹ • x)` of `G` on the `C^n`
  maps `M → F`.
* `TauCeti.mem_invariants_smoothFunctionRep_iff`: its invariant vectors are the maps with
  `f (g • x) = f x`.
* `TauCeti.smoothFunctionRep_comp_subtype`: its restriction to a subgroup `K` is the
  representation of `K`.
* `TauCeti.complexSmoothFunctionRep`: for a real manifold, the same operators on the complex-valued
  `C^n` maps, as a complex representation.
* `TauCeti.smoothLeftTranslate`, `TauCeti.smoothRightTranslate`: for a group `G` with smooth
  multiplication, its two translation representations on `C^∞(G, ℂ)`.
* `TauCeti.smoothLeftInvariant`: the functions with `f (δ * x) = f x` for `δ` in a subgroup `Δ`,
  that is, the smooth functions on `Δ \ G`. They are stable under right translation.
-/

public section

noncomputable section

open scoped ContDiff Manifold Pointwise

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ∞ω}
  {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul I n G M]

variable (𝕜 I M F n G) in
/-- The representation of `G` on the `C^n` maps `f : M → F` by translation of the argument,
`(g • f) x = f (g⁻¹ • x)`. -/
def smoothFunctionRep : Representation 𝕜 G C^n⟮I, M; 𝓘(𝕜, F), F⟯ where
  toFun g :=
    { toFun f := ⟨fun x ↦ f (g⁻¹ • x), f.contMDiff.comp (contMDiff_const_smul g⁻¹)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := LinearMap.ext fun f ↦ ContMDiffMap.ext fun x ↦ congrArg f (by rw [inv_one, one_smul])
  map_mul' g h := LinearMap.ext fun f ↦ ContMDiffMap.ext fun x ↦
    congrArg f (by rw [mul_inv_rev, mul_smul])

@[simp]
theorem smoothFunctionRep_apply_apply (g : G) (f : C^n⟮I, M; 𝓘(𝕜, F), F⟯) (x : M) :
    smoothFunctionRep 𝕜 I M F n G g f x = f (g⁻¹ • x) :=
  (rfl)

/-- On underlying functions, `TauCeti.smoothFunctionRep` is the translation representation
`Representation.funLeft` of `G` on all functions `M → F`, for the trivial action on `F`. -/
theorem coe_smoothFunctionRep_apply (g : G) (f : C^n⟮I, M; 𝓘(𝕜, F), F⟯) :
    ⇑(smoothFunctionRep 𝕜 I M F n G g f) = (Representation.trivial 𝕜 G F).funLeft M g f := by
  ext x
  simp

/-- The invariant vectors of `TauCeti.smoothFunctionRep` are the `C^n` maps that are constant on
the orbits of `G`. It has `high` priority so that `simp` prefers it to the generic
`Representation.mem_invariants`. -/
@[simp high]
theorem mem_invariants_smoothFunctionRep_iff {f : C^n⟮I, M; 𝓘(𝕜, F), F⟯} :
    f ∈ (smoothFunctionRep 𝕜 I M F n G).invariants ↔ ∀ (g : G) (x : M), f (g • x) = f x := by
  rw [Representation.mem_invariants]
  refine ⟨fun h g x ↦ ?_, fun h g ↦ ContMDiffMap.ext fun x ↦ ?_⟩
  · simpa using DFunLike.congr_fun (h g⁻¹) x
  · simpa using h g⁻¹ x

/-- Restricting `TauCeti.smoothFunctionRep` to a subgroup `K` gives the representation of `K`
acting on `M` by restriction. -/
@[simp]
theorem smoothFunctionRep_comp_subtype (K : Subgroup G) :
    (smoothFunctionRep 𝕜 I M F n G).comp K.subtype = smoothFunctionRep 𝕜 I M F n K :=
  MonoidHom.ext fun k ↦ LinearMap.ext fun f ↦ ContMDiffMap.ext fun x ↦ by simp [Subgroup.smul_def]

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul I n G M]

variable (I M n G) in
/-- The representation of `G` on the complex-valued `C^n` maps on a real manifold by translation of
the argument, `(g • f) x = f (g⁻¹ • x)`. Its operators are those of the real representation
`TauCeti.smoothFunctionRep`. -/
def complexSmoothFunctionRep : Representation ℂ G C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ where
  toFun g :=
    { smoothFunctionRep ℝ I M ℂ n G g with
      map_smul' z f := ContMDiffMap.ext fun x ↦ by simp }
  map_one' := LinearMap.ext fun f ↦ LinearMap.congr_fun (map_one (smoothFunctionRep ℝ I M ℂ n G)) f
  map_mul' g h := LinearMap.ext fun f ↦
    LinearMap.congr_fun (map_mul (smoothFunctionRep ℝ I M ℂ n G) g h) f

@[simp]
theorem complexSmoothFunctionRep_apply_apply (g : G) (f : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    complexSmoothFunctionRep I M n G g f x = f (g⁻¹ • x) :=
  smoothFunctionRep_apply_apply g f x

/-- The operators of `TauCeti.complexSmoothFunctionRep` are those of the real representation. -/
theorem complexSmoothFunctionRep_apply_eq_smoothFunctionRep (g : G) (f : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    complexSmoothFunctionRep I M n G g f = smoothFunctionRep ℝ I M ℂ n G g f :=
  ContMDiffMap.ext fun x ↦ by simp

/-- On underlying functions, `TauCeti.complexSmoothFunctionRep` is the translation representation
`Representation.funLeft` of `G` on all functions `M → ℂ`, for the trivial action on `ℂ`. -/
theorem coe_complexSmoothFunctionRep_apply (g : G) (f : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ⇑(complexSmoothFunctionRep I M n G g f) = (Representation.trivial ℂ G ℂ).funLeft M g f := by
  ext x
  simp

/-- The invariant vectors of `TauCeti.complexSmoothFunctionRep` are the `C^n` maps that are constant
on the orbits of `G`. It has `high` priority so that `simp` prefers it to the generic
`Representation.mem_invariants`. -/
@[simp high]
theorem mem_invariants_complexSmoothFunctionRep_iff {f : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯} :
    f ∈ (complexSmoothFunctionRep I M n G).invariants ↔ ∀ (g : G) (x : M), f (g • x) = f x := by
  rw [← mem_invariants_smoothFunctionRep_iff (𝕜 := ℝ)]
  simp only [Representation.mem_invariants, complexSmoothFunctionRep_apply_eq_smoothFunctionRep]

/-- Restricting `TauCeti.complexSmoothFunctionRep` to a subgroup `K` gives the representation of `K`
acting on `M` by restriction. -/
@[simp]
theorem complexSmoothFunctionRep_comp_subtype (K : Subgroup G) :
    (complexSmoothFunctionRep I M n G).comp K.subtype = complexSmoothFunctionRep I M n K :=
  MonoidHom.ext fun k ↦ LinearMap.ext fun f ↦ ContMDiffMap.ext fun x ↦ by simp [Subgroup.smul_def]

end Complex

/-! ### Translation on a group -/

section Translation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [ContMDiffMul I ∞ G]

variable (I G) in
/-- Left translation of complex smooth functions, `(g • f) x = f (g⁻¹ * x)`. -/
def smoothLeftTranslate : Representation ℂ G C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ :=
  complexSmoothFunctionRep I G ∞ G

@[simp]
theorem smoothLeftTranslate_apply (g : G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) (x : G) :
    smoothLeftTranslate I G g f x = f (g⁻¹ * x) := by
  rw [smoothLeftTranslate, complexSmoothFunctionRep_apply_apply, smul_eq_mul]

variable (I G) in
/-- Right translation of complex smooth functions, `(g • f) x = f (x * g)`. This is the action of
the opposite group on the right, along the isomorphism `g ↦ g⁻¹`. -/
def smoothRightTranslate : Representation ℂ G C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ :=
  (complexSmoothFunctionRep I G ∞ Gᵐᵒᵖ).comp (MulEquiv.inv' G).toMonoidHom

@[simp]
theorem smoothRightTranslate_apply (g : G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) (x : G) :
    smoothRightTranslate I G g f x = f (x * g) := by
  simp [smoothRightTranslate]

variable (I) in
/-- The complex smooth functions on `G` with `f (δ * x) = f x` for all `δ ∈ Δ`. They are the smooth
functions on `Δ \ G`. -/
def smoothLeftInvariant (Δ : Subgroup G) : Submodule ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ :=
  Representation.invariants ((smoothLeftTranslate I G).comp Δ.subtype)

/-- Left invariance is the pointwise condition `f (δ * x) = f x`. -/
@[simp]
theorem mem_smoothLeftInvariant_iff {Δ : Subgroup G} {f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯} :
    f ∈ smoothLeftInvariant I Δ ↔ ∀ δ ∈ Δ, ∀ x, f (δ * x) = f x := by
  simp [smoothLeftInvariant, smoothLeftTranslate, Subgroup.smul_def]

/-- A function is left `Δ`-invariant when left translation by `Δ` fixes it. -/
theorem mem_smoothLeftInvariant_iff_smoothLeftTranslate_eq {Δ : Subgroup G}
    {f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯} :
    f ∈ smoothLeftInvariant I Δ ↔ ∀ δ ∈ Δ, smoothLeftTranslate I G δ f = f := by
  simp only [smoothLeftInvariant, Representation.mem_invariants_comp_subtype_iff,
    IsMemLE.le_iff_mem_imp_mem, Representation.mem_stabilizer]

/-- A larger group has fewer invariant functions. -/
theorem smoothLeftInvariant_antitone : Antitone (smoothLeftInvariant I (G := G)) :=
  Representation.invariants_comp_subtype_antitone

/-- Right translation preserves left invariance. -/
theorem smoothRightTranslate_mem_smoothLeftInvariant {Δ : Subgroup G}
    {f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯} (hf : f ∈ smoothLeftInvariant I Δ) (g : G) :
    smoothRightTranslate I G g f ∈ smoothLeftInvariant I Δ :=
  mem_smoothLeftInvariant_iff.mpr fun δ hδ x ↦ by
    simpa only [smoothRightTranslate_apply, mul_assoc] using
      mem_smoothLeftInvariant_iff.mp hf δ hδ (x * g)

/-- Left translation by `g` carries left `Δ`-invariant functions to left `g Δ g⁻¹`-invariant
ones. -/
theorem smoothLeftTranslate_mem_smoothLeftInvariant {Δ : Subgroup G}
    {f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯} (hf : f ∈ smoothLeftInvariant I Δ) (g : G) :
    smoothLeftTranslate I G g f ∈ smoothLeftInvariant I (MulAut.conj g • Δ) := by
  rw [smoothLeftInvariant, ← map_conj_eq_conj_smul, ← Representation.map_invariants_comp_subtype]
  exact Submodule.mem_map_of_mem hf

end Translation

end TauCeti
