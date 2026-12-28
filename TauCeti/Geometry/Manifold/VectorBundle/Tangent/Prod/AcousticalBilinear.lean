/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.TimeSpace
public import TauCeti.Geometry.Manifold.VectorField.Suspension
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Acoustical
import Mathlib.Geometry.Manifold.Algebra.SMul

/-!
# The acoustical bilinear field on `ℝ × N`

Let `h` be a field of continuous bilinear forms on the tangent spaces of a manifold `N`, and on
`ℝ × N`, with time coordinate `t`, let `c` be a function and `v` a time-dependent vector field on
`N`, so `v t x ∈ T_x N`. The *acoustical field* of `c`, `v` and `h` is the field of bilinear
forms on the tangent spaces of `ℝ × N` with

`g ((a, X), (b, Y)) = -c² a b + h (X - a v, Y - b v)`.

Tangent vectors are split into time and space components by
`TauCeti.Manifold.tangentSpaceTimeProdEquiv`. Regularity of `c`, `v` and `h` is not part of the
definition. This file identifies the field at a point with the algebraic form
`LinearMap.BilinForm.acousticalForm`, proves that it is `C^n` within any set where `c`, `v` and `h`
are, and that it is natural under maps `id × φ` of the space factor.

The *material field* `B = ∂_t + v` is the suspension `TauCeti.timeDependentSuspensionField v` of the
velocity. It satisfies `g (w, B) = -c² dt(w)` and `g (B, B) = -c²`, and it is `C^n` within a set
wherever `v` is, by `TauCeti.contMDiffWithinAt_timeDependentSuspensionField`.

## Main definitions and results

* `TauCeti.Manifold.acousticalTangentSpaceBilinear`: the acoustical field.
* `TauCeti.Manifold.toBilinForm_acousticalTangentSpaceBilinear`: at a point it is the acoustical
  form, read through the splitting.
* `TauCeti.Manifold.contMDiffWithinAt_acousticalTangentSpaceBilinear`,
  `TauCeti.Manifold.contMDiffAt_acousticalTangentSpaceBilinear` and
  `TauCeti.Manifold.contMDiffOn_acousticalTangentSpaceBilinear`: its regularity.
* `TauCeti.Manifold.acousticalTangentSpaceBilinear_mfderiv_prodMap_id`: the pullback of an
  acoustical field along `id × φ` is the acoustical field of the pulled-back data.
* `TauCeti.Manifold.acousticalTangentSpaceBilinear_apply_timeDependentSuspensionField`: the pairing
  with the material field.

## References

* W. G. Unruh, *Experimental black-hole evaporation?*, Phys. Rev. Lett. **46** (1981), 1351–1353.
* M. Visser, *Acoustic black holes: horizons, ergospheres and Hawking radiation*, Classical
  Quantum Gravity **15** (1998), 1767–1791, §2.
* D. Christodoulou, *The Formation of Shocks in 3-Dimensional Fluids*, EMS Monographs in
  Mathematics, 2007, Chapter 1.
-/

public section

open Bundle ContinuousLinearMap
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold

variable
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- The **acoustical field** on `ℝ × N` of speed `c` and velocity `v` over the field `h` of
bilinear forms on the tangent spaces of `N`: at each point it pairs `(a, X)` and `(b, Y)` to
`-c² a b + h (X - a v, Y - b v)`. -/
def acousticalTangentSpaceBilinear (c : ℝ × N → ℝ) (v : ℝ → (x : N) → TangentSpace J x)
    (h : Π x : N, TangentSpace J x →L[ℝ] TangentSpace J x →L[ℝ] ℝ) (p : ℝ × N) :
    TangentSpace (𝓘(ℝ).prod J) p →L[ℝ] TangentSpace (𝓘(ℝ).prod J) p →L[ℝ] ℝ :=
  let e := (tangentSpaceTimeProdEquiv (J := J) p).toContinuousLinearMap
  let dt := ContinuousLinearMap.fst ℝ ℝ (TangentSpace J p.2) ∘L e
  let dx := ContinuousLinearMap.snd ℝ ℝ (TangentSpace J p.2) ∘L e - dt.smulRight (v p.1 p.2)
  ContinuousLinearMap.precomp ℝ dx ∘L h p.2 ∘L dx - (c p ^ 2) • dt.smulRight dt

variable {c : ℝ × N → ℝ} {v : ℝ → (x : N) → TangentSpace J x}
  {h : Π x : N, TangentSpace J x →L[ℝ] TangentSpace J x →L[ℝ] ℝ}

/-- Evaluation of the acoustical field. -/
theorem acousticalTangentSpaceBilinear_apply (p : ℝ × N) (u w : TangentSpace (𝓘(ℝ).prod J) p) :
    acousticalTangentSpaceBilinear c v h p u w =
      -(c p ^ 2 * ((tangentSpaceTimeProdEquiv p u).1 * (tangentSpaceTimeProdEquiv p w).1)) +
        h p.2 ((tangentSpaceTimeProdEquiv p u).2 - (tangentSpaceTimeProdEquiv p u).1 • v p.1 p.2)
          ((tangentSpaceTimeProdEquiv p w).2 - (tangentSpaceTimeProdEquiv p w).1 • v p.1 p.2) := by
  simp only [acousticalTangentSpaceBilinear, sub_apply, ContinuousLinearMap.comp_apply,
    precomp_apply, smul_apply, smulRight_apply, coe_fst', coe_snd', smul_eq_mul,
    ContinuousLinearEquiv.coe_coe]
  ring

/-- At a point, the acoustical field is the acoustical form of the values of `c`, `v` and `h`,
read through the splitting into time and space components. -/
theorem toBilinForm_acousticalTangentSpaceBilinear (p : ℝ × N) :
    (acousticalTangentSpaceBilinear c v h p).toBilinForm =
      LinearMap.BilinForm.congr (tangentSpaceTimeProdEquiv (J := J) p).symm.toLinearEquiv
        ((h p.2).toBilinForm.acousticalForm (c p) (v p.1 p.2)) := by
  ext u w
  rw [LinearMap.BilinForm.congr_apply, LinearMap.BilinForm.acousticalForm_apply,
    ContinuousLinearMap.toBilinForm_apply, acousticalTangentSpaceBilinear_apply]
  simp

/-- **Regularity of the acoustical field.** Within a set `s`, at a point where the speed `c`, the
time-dependent velocity field `v` and the field `(t, x) ↦ h x` of bilinear forms are `C^n` within
`s`, the acoustical field is `C^n` within `s`, as a section of the bundle of tangent bilinear forms
of `ℝ × N`. This includes `n = 0`. -/
theorem contMDiffWithinAt_acousticalTangentSpaceBilinear [IsManifold J 1 N] {n : ℕ∞ω}
    {s : Set (ℝ × N)} {p₀ : ℝ × N} (hc : ContMDiffWithinAt (𝓘(ℝ).prod J) 𝓘(ℝ) n c s p₀)
    (hv : ContMDiffWithinAt (𝓘(ℝ).prod J) J.tangent n
      (fun p ↦ TotalSpace.mk' F (E := TangentSpace J) p.2 (v p.1 p.2)) s p₀)
    (hh : ContMDiffWithinAt (𝓘(ℝ).prod J) (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun p ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun x : N ↦ TangentSpace J x →L[ℝ] TangentSpace J x →L[ℝ] ℝ) p.2 (h p.2)) s p₀) :
    ContMDiffWithinAt (𝓘(ℝ).prod J) ((𝓘(ℝ).prod J).prod 𝓘(ℝ, ℝ × F →L[ℝ] ℝ × F →L[ℝ] ℝ)) n
      (fun p ↦ TotalSpace.mk' (ℝ × F →L[ℝ] ℝ × F →L[ℝ] ℝ) p
        (acousticalTangentSpaceBilinear c v h p)) s p₀ := by
  rw [contMDiffWithinAt_section_iff]
  -- The coordinate expressions of `v` and `h` in the trivializations at `p₀`.
  let V : ℝ × N → F := fun p ↦ (trivializationAt F (TangentSpace J) p₀.2 ⟨p.2, v p.1 p.2⟩).2
  have hV : ContMDiffWithinAt (𝓘(ℝ).prod J) 𝓘(ℝ, F) n V s p₀ :=
    (contMDiffWithinAt_totalSpace_iff.mp hv).2
  have hH := (contMDiffWithinAt_totalSpace_iff.mp hh).2
  -- In the trivialization at `p₀` the field is the acoustical form of the coordinate expressions
  -- of `c`, `v` and `h`. Here `dt` and `D p` are the coordinate expressions of the forms `dt` and
  -- `dx - v dt`.
  let dt := ContinuousLinearMap.fst ℝ ℝ F
  let L : F →L[ℝ] ℝ × F →L[ℝ] F := smulRightL ℝ ℝ ℝ (ℝ × F) F dt
  let D : ℝ × N → ℝ × F →L[ℝ] F := fun p ↦ .snd ℝ ℝ F - L (V p)
  have hD : ContMDiffWithinAt (𝓘(ℝ).prod J) 𝓘(ℝ, ℝ × F →L[ℝ] F) n D s p₀ :=
    contMDiffWithinAt_const.sub (L.contMDiff.contMDiffAt.comp_contMDiffWithinAt p₀ hV)
  have key := (((compL ℝ (ℝ × F) F ℝ).flip.contMDiff.contMDiffAt.comp_contMDiffWithinAt p₀
    hD).clm_comp (hH.clm_comp hD)).sub
      ((hc.pow 2).smul (contMDiffWithinAt_const (c := dt.smulRight dt)))
  -- The two expressions agree near `p₀`, also at `p₀` itself, which need not lie in `s`.
  refine contMDiffWithinAt_insert_self.mp ((contMDiffWithinAt_insert_self.mpr
    key).congr_of_eventuallyEq_of_mem ?_ (Set.mem_insert _ _))
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((trivializationAt (ℝ × F)
    (TangentSpace (𝓘(ℝ).prod J) : ℝ × N → Type _) p₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt (ℝ × F) _ p₀))] with q hq
  have hq₂ : q.2 ∈ (trivializationAt F (TangentSpace J : N → Type _) p₀.2).baseSet := by
    simp only [TangentBundle.trivializationAt_baseSet] at hq ⊢
    exact hq.2
  have hq' : q ∈ (chartAt (ModelProd ℝ G) p₀).source := by simpa using hq
  have hvq : (trivializationAt F (TangentSpace J) p₀.2).symmL ℝ q.2 (V q) = v q.1 q.2 := by
    rw [Trivialization.symmL_apply _ hq₂]
    exact Trivialization.symm_apply_apply_mk _ hq₂ _
  refine ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ ?_
  simp only [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ hq hq (by simp)]
  simp only [D, L, dt, Pi.smul_apply', Function.comp_apply, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, flip_apply, compL_apply, smulRightL_apply_apply,
    smulRight_apply, coe_fst', coe_snd', smul_eq_mul]
  rw [inCoordinates_apply_eq₂ hq₂ hq₂ (by simp)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_apply]
  rw [← Trivialization.symmL_apply (R := ℝ) _ hq, ← Trivialization.symmL_apply (R := ℝ) _ hq,
    ← Trivialization.symmL_apply (R := ℝ) _ hq₂, ← Trivialization.symmL_apply (R := ℝ) _ hq₂,
    acousticalTangentSpaceBilinear_apply,
    tangentSpaceTimeProdEquiv_symmL_trivializationAt hq',
    tangentSpaceTimeProdEquiv_symmL_trivializationAt hq']
  simp only [map_sub, map_smul, hvq]
  ring

/-- The acoustical field is `C^n` at a point where the speed `c`, the velocity field `v` and the
field `h` of bilinear forms are. -/
theorem contMDiffAt_acousticalTangentSpaceBilinear [IsManifold J 1 N] {n : ℕ∞ω}
    {p₀ : ℝ × N} (hc : ContMDiffAt (𝓘(ℝ).prod J) 𝓘(ℝ) n c p₀)
    (hv : ContMDiffAt (𝓘(ℝ).prod J) J.tangent n
      (fun p ↦ TotalSpace.mk' F (E := TangentSpace J) p.2 (v p.1 p.2)) p₀)
    (hh : ContMDiffAt J (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) x (h x)) p₀.2) :
    ContMDiffAt (𝓘(ℝ).prod J) ((𝓘(ℝ).prod J).prod 𝓘(ℝ, ℝ × F →L[ℝ] ℝ × F →L[ℝ] ℝ)) n
      (fun p ↦ TotalSpace.mk' (ℝ × F →L[ℝ] ℝ × F →L[ℝ] ℝ) p
        (acousticalTangentSpaceBilinear c v h p)) p₀ :=
  (contMDiffWithinAt_acousticalTangentSpaceBilinear hc.contMDiffWithinAt hv.contMDiffWithinAt
    (hh.comp p₀ contMDiffAt_snd).contMDiffWithinAt).contMDiffAt Filter.univ_mem

/-- The acoustical field is `C^n` on any set `s` of `ℝ × N` on which the speed `c`, the velocity
field `v` and the field `(t, x) ↦ h x` of bilinear forms are. -/
theorem contMDiffOn_acousticalTangentSpaceBilinear [IsManifold J 1 N] {n : ℕ∞ω}
    {s : Set (ℝ × N)} (hc : ContMDiffOn (𝓘(ℝ).prod J) 𝓘(ℝ) n c s)
    (hv : ContMDiffOn (𝓘(ℝ).prod J) J.tangent n
      (fun p ↦ TotalSpace.mk' F (E := TangentSpace J) p.2 (v p.1 p.2)) s)
    (hh : ContMDiffOn (𝓘(ℝ).prod J) (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun p ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun x : N ↦ TangentSpace J x →L[ℝ] TangentSpace J x →L[ℝ] ℝ) p.2 (h p.2)) s) :
    ContMDiffOn (𝓘(ℝ).prod J) ((𝓘(ℝ).prod J).prod 𝓘(ℝ, ℝ × F →L[ℝ] ℝ × F →L[ℝ] ℝ)) n
      (fun p ↦ TotalSpace.mk' (ℝ × F →L[ℝ] ℝ × F →L[ℝ] ℝ) p
        (acousticalTangentSpaceBilinear c v h p)) s :=
  fun p hp ↦ contMDiffWithinAt_acousticalTangentSpaceBilinear (hc p hp) (hv p hp)
    (hh p hp)

/-! ### The material field -/

/-- The material field `B = ∂_t + v`, the suspension of the velocity, pairs with every vector `w` to
`-c² dt(w)` under the acoustical field. -/
theorem acousticalTangentSpaceBilinear_apply_timeDependentSuspensionField (p : ℝ × N)
    (w : TangentSpace (𝓘(ℝ).prod J) p) :
    acousticalTangentSpaceBilinear c v h p w (timeDependentSuspensionField v p) =
      -(c p ^ 2 * (tangentSpaceTimeProdEquiv p w).1) := by
  rw [acousticalTangentSpaceBilinear_apply, tangentSpaceTimeProdEquiv_timeDependentSuspensionField]
  simp

/-- The material field `B = ∂_t + v` has square `-c²` under the acoustical field. -/
@[simp]
theorem acousticalTangentSpaceBilinear_timeDependentSuspensionField_self (p : ℝ × N) :
    acousticalTangentSpaceBilinear c v h p (timeDependentSuspensionField v p)
      (timeDependentSuspensionField v p) = -c p ^ 2 := by
  rw [acousticalTangentSpaceBilinear_apply_timeDependentSuspensionField,
    tangentSpaceTimeProdEquiv_timeDependentSuspensionField, mul_one]

variable {G' : Type*} [TopologicalSpace G'] {F' : Type*} [NormedAddCommGroup F']
  [NormedSpace ℝ F'] {J' : ModelWithCorners ℝ F' G'} {N' : Type*} [TopologicalSpace N']
  [ChartedSpace G' N']

/-- **Naturality of the acoustical field.** Let `φ : N' → N` be differentiable at `p.2`, and at the
point `p` only, let the speed `c'` be `c ∘ (id × φ)`, let the velocity `v'` be `φ`-related to `v`
and let the forms `h'` be the pullback of `h` by `φ`. Then the acoustical field of `c'`, `v'` and
`h'` on `ℝ × N'` is the pullback along `id × φ` of that of `c`, `v` and `h`. For a covering `φ`,
this compares the acoustical field of periodic data with that of the data on the quotient. -/
theorem acousticalTangentSpaceBilinear_mfderiv_prodMap_id {φ : N' → N} {p : ℝ × N'}
    {c' : ℝ × N' → ℝ} {v' : ℝ → (x : N') → TangentSpace J' x}
    {h' : Π x : N', TangentSpace J' x →L[ℝ] TangentSpace J' x →L[ℝ] ℝ}
    (hφ : MDifferentiableAt J' J φ p.2) (hc : c' p = c (p.1, φ p.2))
    (hv : mfderiv J' J φ p.2 (v' p.1 p.2) = v p.1 (φ p.2))
    (hh : ∀ X Y : TangentSpace J' p.2,
      h' p.2 X Y = h (φ p.2) (mfderiv J' J φ p.2 X) (mfderiv J' J φ p.2 Y))
    (u w : TangentSpace (𝓘(ℝ).prod J') p) :
    acousticalTangentSpaceBilinear c v h (p.1, φ p.2)
        (mfderiv (𝓘(ℝ).prod J') (𝓘(ℝ).prod J) (Prod.map id φ) p u)
        (mfderiv (𝓘(ℝ).prod J') (𝓘(ℝ).prod J) (Prod.map id φ) p w) =
      acousticalTangentSpaceBilinear c' v' h' p u w := by
  have hsub (a : ℝ) (X : TangentSpace J' p.2) :
      mfderiv J' J φ p.2 (X - a • v' p.1 p.2) = mfderiv J' J φ p.2 X - a • v p.1 (φ p.2) := by
    rw [map_sub, map_smul, hv]
  rw [acousticalTangentSpaceBilinear_apply, acousticalTangentSpaceBilinear_apply,
    tangentSpaceTimeProdEquiv_mfderiv_prodMap_id hφ,
    tangentSpaceTimeProdEquiv_mfderiv_prodMap_id hφ, hh, hc, hsub, hsub]

end TauCeti.Manifold
