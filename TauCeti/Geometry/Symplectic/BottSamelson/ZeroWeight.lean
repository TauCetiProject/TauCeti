/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.BottSamelson.Restriction
import TauCeti.Geometry.Manifold.Projectivization.Map
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.LinearAlgebra.ExtendByZero
import TauCeti.LinearAlgebra.Projectivization.CoordinateHyperplane

/-!
# The word `121` Bott–Samelson variety at the boundary weight `a = 0`

Let `X = {(L₁, P, L) | L₁ ⊆ P₀, L₁ ⊆ P, L ⊆ P}` be the Bott–Samelson variety of the word `121`
(`TauCeti.BottSamelson.variety`), with `P₀ = span(e₀, e₁)`, carrying the restriction
`ω_(a,b,c)` of the ambient form `a σ₁ + b σ₂ + c σ₁` (`TauCeti.BottSamelson.varietyForm`). For
positive weights it is symplectic (`TauCeti.BottSamelson.isSymplectic_varietyForm`). This file
studies the boundary weight `a = 0`, where the first line `L₁` no longer contributes.

**The form is pulled back from the flags.** Let `π(L₁, P, L) = (L, P)` be the projection of `X` to
the flag manifold of `ℂ³`, read in the ambient model as the point `(P^⊥, L)` of `CP² × CP²`
(`TauCeti.BottSamelson.flagPoint`). At `a = 0` the ambient form has no component on the first
factor, so

`ω_(0,b,c) = π^* (b σ₂ + c σ₁)` (`TauCeti.BottSamelson.varietyForm_zero_left`),

the pullback along `π` of the weighted Kirillov–Kostant–Souriau forms of the planes and the lines.
Hence every tangent vector killed by the derivative of `π` lies in the kernel of `ω_(0,b,c)`
(`TauCeti.BottSamelson.eval₂_varietyForm_zero_left_eq_zero`), and `ω_(0,b,c)` vanishes along every
map into `X` on which `π` is constant
(`TauCeti.BottSamelson.mpullback_varietyForm_zero_left_eq_zero`). This is the symplectic
counterpart of the moment map at `a = 0`, which forgets `L₁` too
(`TauCeti.BottSamelson.moment_zero_left`).

**Degeneracy along the exceptional fibres.** Over a flag `(L, P₀)` the fibre of `π` is the
projective line of all the lines of `P₀`
(`TauCeti.BottSamelson.exists_ne_finrank_eq_one_le_initialPlane_le_iff`). It is parametrized by
the smooth map

`[u₀ : u₁] ↦ ([u₀ : u₁ : 0], P₀, L)` (`TauCeti.BottSamelson.exceptionalFiber`)

from `ℂP¹`, with injective derivative
(`TauCeti.BottSamelson.injective_mfderiv_exceptionalFiber`), along which `π` is constant
(`TauCeti.BottSamelson.flagPoint_exceptionalFiber`). So `ω_(0,b,c)` vanishes on every exceptional
fibre (`TauCeti.BottSamelson.mpullback_exceptionalFiber_varietyForm_zero_left_eq_zero`), and its
tangent lines lie in the kernel of `ω_(0,b,c)`: at every point of the exceptional locus `P = P₀`
the form `ω_(0,b,c)` is degenerate
(`TauCeti.BottSamelson.exists_ne_zero_forall_eval₂_varietyForm_zero_left_eq_zero`). In particular
`ω_(0,b,c)` is not symplectic, for any weights `b` and `c`
(`TauCeti.BottSamelson.not_isSymplectic_varietyForm_zero_left`), although it is closed
(`TauCeti.BottSamelson.isClosed_varietyForm`) and its moment image is still the hexagon
(`TauCeti.BottSamelson.moment_ambientPoint_range`): the boundary moment image is a statement about
the flags and the surjectivity of `π`, not a consequence of a symplectic theorem on `X`.

## Main definitions

* `TauCeti.BottSamelson.flagPoint`: the projection `(L₁, P, L) ↦ (P^⊥, L)` of `X` to the line and
  plane factors of the ambient model.
* `TauCeti.BottSamelson.exceptionalFiber`: the exceptional fibre
  `[u₀ : u₁] ↦ ([u₀ : u₁ : 0], P₀, L)` of `π` over a flag `(L, P₀)`.

## Main results

* `TauCeti.BottSamelson.varietyForm_zero_left`: at `a = 0` the form of `X` is pulled back along
  `π` from `b σ₂ + c σ₁`.
* `TauCeti.BottSamelson.eval₂_varietyForm_zero_left_eq_zero`: the kernel of the derivative of `π`
  lies in the kernel of the form.
* `TauCeti.BottSamelson.mpullback_exceptionalFiber_varietyForm_zero_left_eq_zero`: the form
  vanishes on the exceptional fibres.
* `TauCeti.BottSamelson.exists_ne_zero_forall_eval₂_varietyForm_zero_left_eq_zero`,
  `TauCeti.BottSamelson.not_isSymplectic_varietyForm_zero_left`: the form is degenerate along the
  exceptional locus, so it is not symplectic.

## References

* L. Escobar, *Brick manifolds and toric varieties of brick polytopes*, Electron. J. Combin. 23
  (2016), §3.2 (Bott–Samelson varieties inside products of Grassmannians, and the forms on them
  for nonnegative weights).
* R. Bott and H. Samelson, *Applications of the theory of Morse to symmetric spaces*, Amer. J.
  Math. 80 (1958), 964–1029 (the manifolds of a word and their maps to the flag manifold).
-/

public section

noncomputable section

open Function Projectivization
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace TauCeti.BottSamelson

open ComplexProjectiveSpace

variable {b c : ℝ}

/-! ### The projection to the flags -/

/-- The **flag point** of a point `(L₁, P, L)` of the Bott–Samelson variety: the point `(P^⊥, L)`
of the plane and line factors of the ambient model `CP² × CP²`. It is the projection
`π(L₁, P, L) = (L, P)` of the variety to the flag manifold of `ℂ³`, which forgets the first
line. -/
def flagPoint (x : variety) : ComplexProjectiveSpace 2 × ComplexProjectiveSpace 2 :=
  (ambientPoint x).2

theorem flagPoint_def (x : variety) : flagPoint x = (ambientPoint x).2 :=
  (rfl)

/-- The flag point of `(L₁, P, L)` is `(P^⊥, L)`: the plane `P` is read through the conjugation of
`CP²`, and the line `L` through the identification `ℙ ℂ (Fin 3 → ℂ) ≃ CP²`. -/
@[simp]
theorem flagPoint_apply (x : variety) :
    flagPoint x =
      (conjugation 2 ((homeomorphProjectivization 2).symm
          (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)).2.1),
        (homeomorphProjectivization 2).symm
          (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)).2.2) := by
  rw [flagPoint_def, ambientPoint_apply]

/-- The flag point is smooth for the underlying real manifolds. -/
theorem contMDiff_flagPoint :
    ContMDiff 𝓘(ℝ, Fin 3 → ℂ) (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ)) ∞ flagPoint :=
  contMDiff_snd.comp
    (contMDiff_ambientPoint.comp (isSmoothEmbedding_subtypeVal_variety_real ∞).contMDiff)

/-! ### The form at `a = 0` -/

variable (b c) in
/-- **At `a = 0` the form of the variety is pulled back from the flags.** The restriction of
`0 σ₁ + b σ₂ + c σ₁` to the Bott–Samelson variety is the pullback along the flag point
`(L₁, P, L) ↦ (P^⊥, L)` of the form `b σ₂ + c σ₁` of the plane and line factors, with
`σ₂ = 2π ω_FS` and `σ₁ = -2π ω_FS`. -/
theorem varietyForm_zero_left :
    varietyForm 0 b c =
      SmoothForm.mpullback flagPoint contMDiff_flagPoint
        ((b • (2 * Real.pi) • fubiniStudyForm 2).prod
          (c • (-(2 * Real.pi)) • fubiniStudyForm 2)) := by
  rw [varietyForm_def, ambientForm_def, zero_smul, SmoothTwoForm.prod_def, map_zero, zero_add,
    SmoothForm.mpullback_mpullback]
  exact SmoothForm.mpullback_congr _ _ (funext flagPoint_def).symm _

/-- **The kernel of the derivative of the flag point lies in the kernel of the form at `a = 0`.**
A tangent vector of the Bott–Samelson variety whose image under the derivative of
`(L₁, P, L) ↦ (P^⊥, L)` vanishes pairs to zero with every tangent vector under the restriction of
`0 σ₁ + b σ₂ + c σ₁`. -/
theorem eval₂_varietyForm_zero_left_eq_zero {x : variety} {v : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) x}
    (hv : mfderiv 𝓘(ℝ, Fin 3 → ℂ) (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ)) flagPoint x v = 0)
    (w : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) x) : (varietyForm 0 b c).eval₂ x v w = 0 := by
  rw [varietyForm_zero_left, SmoothForm.eval₂_mpullback, hv, SmoothBundleForm.eval₂_zero_left]

/-- **The form at `a = 0` vanishes along the fibres of the projection to the flags.** The
restriction of `0 σ₁ + b σ₂ + c σ₁` pulls back to zero along every smooth map into the
Bott–Samelson variety on which the flag point `(L₁, P, L) ↦ (P^⊥, L)` is constant. -/
theorem mpullback_varietyForm_zero_left_eq_zero {E' H' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold I' ∞ N] {f : N → variety}
    (hf : ContMDiff I' 𝓘(ℝ, Fin 3 → ℂ) ∞ f)
    {p : ComplexProjectiveSpace 2 × ComplexProjectiveSpace 2} (hp : ∀ y, flagPoint (f y) = p) :
    SmoothForm.mpullback f hf (varietyForm 0 b c) = 0 := by
  have hconst : flagPoint ∘ f = fun _ ↦ p := funext hp
  rw [varietyForm_zero_left, SmoothForm.mpullback_mpullback]
  refine Subtype.ext ?_
  rw [SmoothForm.coe_mpullback, hconst, mpullback_const two_ne_zero, ZeroMemClass.coe_zero]

/-! ### The exceptional fibres -/

private theorem extendByZero_castSucc_injective :
    Injective (Function.ExtendByZero.linearMap ℂ ℂ (Fin.castSucc : Fin 2 → Fin 3)) :=
  extend_injective (Fin.castSucc_injective 2) 0

/-- The inclusion `(u₀, u₁) ↦ (u₀, u₁, 0)` of `ℂ²` onto the plane `P₀ = ker e₂`, extension by
zero along `Fin.castSucc`. -/
private theorem extendByZero_castSucc_apply (u : Fin 2 → ℂ) :
    Function.ExtendByZero.linearMap ℂ ℂ (Fin.castSucc : Fin 2 → Fin 3) u = ![u 0, u 1, 0] := by
  rw [Function.ExtendByZero.linearMap_castSucc_apply]
  ext i
  fin_cases i <;> rfl

/-- The vector `(u₀, u₁, 0)` is nonzero when `(u₀, u₁)` is, by injectivity of the inclusion. -/
private theorem vecCons_zero_ne_zero {u : Fin 2 → ℂ} (hu : u ≠ 0) : ![u 0, u 1, 0] ≠ 0 := by
  rw [← extendByZero_castSucc_apply]
  exact (map_ne_zero_iff _ extendByZero_castSucc_injective).2 hu

/-- The covector `e₂`, whose kernel is the plane `P₀`, is nonzero. -/
private theorem single_two_ne_zero : (Pi.single 2 1 : Fin 3 → ℂ) ≠ 0 := by
  simp

/-- The inclusion `[u₀ : u₁] ↦ [u₀ : u₁ : 0]` of `ℂP¹` in `ℂP²` is a smooth embedding for the
underlying real manifolds. -/
private theorem isSmoothEmbedding_map_extendByZero_castSucc :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) ∞
      (map (Function.ExtendByZero.linearMap ℂ ℂ Fin.castSucc) extendByZero_castSucc_injective) :=
  isSmoothEmbedding_map (𝕜' := ℝ) _ _ (by simp)

/-- A point of the exceptional fibre over `(L, P₀)` lies in the variety. -/
private theorem mem_variety_exceptionalFiber {L : ℙ ℂ (Fin 3 → ℂ)}
    (hL : (mk ℂ (Pi.single 2 1) single_two_ne_zero).orthogonal L) (y : ℙ ℂ (Fin 2 → ℂ)) :
    (map (Function.ExtendByZero.linearMap ℂ ℂ Fin.castSucc) extendByZero_castSucc_injective y,
      mk ℂ (Pi.single 2 1) single_two_ne_zero, L) ∈ variety := by
  have h := range_map_extendByZero_castSucc extendByZero_castSucc_injective ▸ Set.mem_range_self y
  exact (mem_variety_iff _).2 ⟨h, orthogonal_comm.1 h, hL⟩

/-- The **exceptional fibre** over a flag `(L, P₀)`, for a line `L` of `P₀ = ker e₂`: the map
`[u₀ : u₁] ↦ ([u₀ : u₁ : 0], P₀, L)` from `ℂP¹` to the Bott–Samelson variety. Its image is the
fibre of the projection `(L₁, P, L) ↦ (L, P)` to the flag manifold over `(L, P₀)`, the projective
line of all the lines `L₁` of `P₀`. -/
def exceptionalFiber {L : ℙ ℂ (Fin 3 → ℂ)}
    (hL : (mk ℂ (Pi.single 2 1) (by simp)).orthogonal L) (y : ℙ ℂ (Fin 2 → ℂ)) : variety :=
  ⟨_, mem_variety_exceptionalFiber hL y⟩

/-- The exceptional fibre over `(L, P₀)` sends a point `y` of `ℂP¹` to the triple `(ι y, P₀, L)`,
where `ι` is the inclusion `[u₀ : u₁] ↦ [u₀ : u₁ : 0]` of `ℂP¹` in `ℂP²` induced by extension by
zero along `Fin.castSucc`. -/
theorem coe_exceptionalFiber {L : ℙ ℂ (Fin 3 → ℂ)}
    (hL : (mk ℂ (Pi.single 2 1) (by simp)).orthogonal L) (y : ℙ ℂ (Fin 2 → ℂ)) :
    (exceptionalFiber hL y : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)) =
      (map (Function.ExtendByZero.linearMap ℂ ℂ Fin.castSucc)
          (by exact extendByZero_castSucc_injective) y,
        mk ℂ (Pi.single 2 1) (by simp), L) :=
  (rfl)

/-- The exceptional fibre over `(L, P₀)` sends `[u₀ : u₁]` to the triple
`([u₀ : u₁ : 0], P₀, L)`. -/
@[simp]
theorem coe_exceptionalFiber_mk {L : ℙ ℂ (Fin 3 → ℂ)}
    (hL : (mk ℂ (Pi.single 2 1) (by simp)).orthogonal L) (u : Fin 2 → ℂ) (hu : u ≠ 0) :
    (exceptionalFiber hL (mk ℂ u hu) : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)) =
      (mk ℂ ![u 0, u 1, 0] (by exact vecCons_zero_ne_zero hu), mk ℂ (Pi.single 2 1) (by simp),
        L) := by
  rw [coe_exceptionalFiber, map_mk]
  refine Prod.ext ((mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨1, ?_⟩) rfl
  rw [one_smul, extendByZero_castSucc_apply]

/-- The projection to the flags sends every point of the exceptional fibre over `(L, P₀)` to the
flag `(L, P₀)`, read in the ambient model as the point `(P₀^⊥, L)` of `CP² × CP²`. -/
theorem flagPoint_exceptionalFiber {L : ℙ ℂ (Fin 3 → ℂ)}
    (hL : (mk ℂ (Pi.single 2 1) (by simp)).orthogonal L) (y : ℙ ℂ (Fin 2 → ℂ)) :
    flagPoint (exceptionalFiber hL y) =
      (conjugation 2 ((homeomorphProjectivization 2).symm (mk ℂ (Pi.single 2 1) (by simp))),
        (homeomorphProjectivization 2).symm L) := by
  rw [flagPoint_apply, coe_exceptionalFiber]

/-- The exceptional fibre is smooth for the underlying real manifolds. -/
theorem contMDiff_exceptionalFiber {L : ℙ ℂ (Fin 3 → ℂ)}
    (hL : (mk ℂ (Pi.single 2 1) (by simp)).orthogonal L) :
    ContMDiff 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ (exceptionalFiber hL) := by
  rw [(isSmoothEmbedding_subtypeVal_variety_real ∞).contMDiff_iff_comp]
  -- In the ambient product the fibre is `y ↦ ([u₀ : u₁ : 0], P₀, L)`.
  exact isSmoothEmbedding_map_extendByZero_castSucc.contMDiff.prodMk
    (contMDiff_const.prodMk contMDiff_const)

/-- **The exceptional fibre is an immersion**: its derivative is injective at every point, since
its first component `[u₀ : u₁] ↦ [u₀ : u₁ : 0]` is a smooth embedding of `ℂP¹` in `ℂP²`. -/
theorem injective_mfderiv_exceptionalFiber {L : ℙ ℂ (Fin 3 → ℂ)}
    (hL : (mk ℂ (Pi.single 2 1) (by simp)).orthogonal L) (y : ℙ ℂ (Fin 2 → ℂ)) :
    Injective (mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) (exceptionalFiber hL) y) := by
  have hval : ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) ∞
      (fun x : variety ↦ (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)).1) :=
    contMDiff_fst.comp (isSmoothEmbedding_subtypeVal_variety_real ∞).contMDiff
  -- The first component of the exceptional fibre is the embedding `[u₀ : u₁] ↦ [u₀ : u₁ : 0]`.
  have hcomp : (fun x : variety ↦
      (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)).1) ∘ exceptionalFiber hL =
      map (Function.ExtendByZero.linearMap ℂ ℂ Fin.castSucc) extendByZero_castSucc_injective :=
    funext fun y ↦ by rw [comp_apply, coe_exceptionalFiber]
  have hinj := isSmoothEmbedding_map_extendByZero_castSucc.isImmersion.mfderiv_injective (by simp) y
  rw [← hcomp, mfderiv_comp y (hval.mdifferentiableAt (by simp))
    ((contMDiff_exceptionalFiber hL).mdifferentiableAt (by simp)),
    ContinuousLinearMap.coe_comp] at hinj
  exact hinj.of_comp

/-- **The form at `a = 0` vanishes on the exceptional fibres.** The restriction of
`0 σ₁ + b σ₂ + c σ₁` to the Bott–Samelson variety pulls back to zero along the exceptional fibre
`[u₀ : u₁] ↦ ([u₀ : u₁ : 0], P₀, L)`, since the flag point is constant along it. -/
theorem mpullback_exceptionalFiber_varietyForm_zero_left_eq_zero {L : ℙ ℂ (Fin 3 → ℂ)}
    (hL : (mk ℂ (Pi.single 2 1) (by simp)).orthogonal L) :
    SmoothForm.mpullback (exceptionalFiber hL) (contMDiff_exceptionalFiber hL)
      (varietyForm 0 b c) = 0 :=
  mpullback_varietyForm_zero_left_eq_zero _ (flagPoint_exceptionalFiber hL)

/-! ### Degeneracy along the exceptional locus -/

/-- The tangent vectors of the exceptional fibre lie in the kernel of the derivative of the flag
point. -/
private theorem mfderiv_flagPoint_mfderiv_exceptionalFiber {L : ℙ ℂ (Fin 3 → ℂ)}
    (hL : (mk ℂ (Pi.single 2 1) (by simp)).orthogonal L) (y : ℙ ℂ (Fin 2 → ℂ))
    (u : TangentSpace 𝓘(ℝ, Fin 1 → ℂ) y) :
    mfderiv 𝓘(ℝ, Fin 3 → ℂ) (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ)) flagPoint
        (exceptionalFiber hL y)
        (mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) (exceptionalFiber hL) y u) = 0 := by
  have hconst : flagPoint ∘ exceptionalFiber hL = fun _ ↦ flagPoint (exceptionalFiber hL y) :=
    funext fun y' ↦ by rw [comp_apply, flagPoint_exceptionalFiber, flagPoint_exceptionalFiber]
  rw [← mfderiv_comp_apply y (contMDiff_flagPoint.mdifferentiableAt (by simp))
    ((contMDiff_exceptionalFiber hL).mdifferentiableAt (by simp)), hconst, mfderiv_const]
  -- the zero map sends `u` to the zero of `T(ℂP² × ℂP²)`, which is the zero of `ℂ² × ℂ²`
  rfl

/-- **The form at `a = 0` is degenerate along the exceptional locus.** At every point
`(L₁, P₀, L)` of the Bott–Samelson variety whose plane is `P₀ = ker e₂`, the restriction of
`0 σ₁ + b σ₂ + c σ₁` has a nonzero tangent vector in its kernel: a tangent vector of the
exceptional fibre through the point. -/
theorem exists_ne_zero_forall_eval₂_varietyForm_zero_left_eq_zero {x : variety}
    (hx : (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)).2.1 =
      mk ℂ (Pi.single 2 1) (by simp)) :
    ∃ v : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) x, v ≠ 0 ∧ ∀ w, (varietyForm 0 b c).eval₂ x v w = 0 := by
  have hxX := (mem_variety_iff _).1 x.property
  have hL : (mk ℂ (Pi.single 2 1) (by simp)).orthogonal
      (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)).2.2 :=
    hx ▸ hxX.2.2
  obtain ⟨y, hy⟩ : x.val.1 ∈ Set.range (map _ extendByZero_castSucc_injective) :=
    range_map_extendByZero_castSucc extendByZero_castSucc_injective ▸ hxX.1
  -- The point is the image of `y` under the exceptional fibre over `(L, P₀)`.
  have hxF : exceptionalFiber hL y = x := Subtype.ext (by rw [coe_exceptionalFiber, hy, ← hx])
  rw [← hxF]
  -- `T_y ℂP¹` is the nonzero space `ℂ¹`.
  have : Nontrivial (TangentSpace 𝓘(ℝ, Fin 1 → ℂ) y) := inferInstanceAs (Nontrivial (Fin 1 → ℂ))
  obtain ⟨u, hu⟩ := exists_ne (0 : TangentSpace 𝓘(ℝ, Fin 1 → ℂ) y)
  exact ⟨_, (map_ne_zero_iff _ (injective_mfderiv_exceptionalFiber hL y)).2 hu,
    eval₂_varietyForm_zero_left_eq_zero (mfderiv_flagPoint_mfderiv_exceptionalFiber hL y u)⟩

variable (b c) in
/-- **The form at `a = 0` is degenerate.** For all weights `b` and `c`, the restriction of
`0 σ₁ + b σ₂ + c σ₁` to the Bott–Samelson variety is degenerate, at the points of the
exceptional locus. It is nevertheless closed (`TauCeti.BottSamelson.isClosed_varietyForm`). -/
theorem not_isNondegenerate_varietyForm_zero_left : ¬(varietyForm 0 b c).IsNondegenerate := by
  rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft]
  intro h
  -- the point `([e₀], P₀, [e₀])` lies in the exceptional locus
  obtain ⟨v, hv, hvw⟩ := exists_ne_zero_forall_eval₂_varietyForm_zero_left_eq_zero (b := b) (c := c)
    (x := ⟨_, mk_single_mem_variety⟩) rfl
  exact hv (h _ v hvw)

variable (b c) in
/-- The restriction of `0 σ₁ + b σ₂ + c σ₁` to the Bott–Samelson variety is not symplectic. -/
theorem not_isSymplectic_varietyForm_zero_left : ¬(varietyForm 0 b c).IsSymplectic :=
  fun h ↦ not_isNondegenerate_varietyForm_zero_left b c h.isNondegenerate

end TauCeti.BottSamelson
