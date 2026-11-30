/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.CompactOpen
public import TauCeti.Topology.Algebra.Projectivization

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Field.Basic

/-!
# Prescribed infinity germs and the compact-open mapping space

Following Browning–Sawin (*A geometric version of the circle method*, §7) and the Layer 11
specification of `ExponentialSumsAndCircleMethodPartII`, we study continuous maps
`F : ℙ¹(ℂ) → Y ⊂ ℙⁿ(ℂ)` whose finite points `finitePoint T = [T : 1]` land in the affine chart
`x₀ ≠ 0` and whose germ at `pointNearInfinity 0 = [1 : 0]` admits a local homogeneous lift of the
form `(z ^ d + O(z ^ (d + 1)), x + O(z))` in the coordinate `z = 1 / T`.

The space `Hco Y d x` is the subtype of `C(ℙ¹(ℂ), Y)` cut out by `PrescribedGerm Y d x`, equipped
with the subspace compact-open topology.

## Main definitions

* `TauCeti.finitePoint`, `TauCeti.pointNearInfinity`: the two standard affine parametrizations of
  `Projectivization ℂ (Fin 2 → ℂ)`.
* `TauCeti.PrescribedGerm`: the pointwise asymptotic infinity-germ condition on
  `F : C(ℙ¹(ℂ), Y)`.
* `TauCeti.Hco`: the subtype of `C(ℙ¹(ℂ), Y)` satisfying `PrescribedGerm`, with its subspace
  compact-open topology.
* `TauCeti.fixedLeadingPolyEval`, `TauCeti.fixedLeadingProjMap`: the projective extension of a
  polynomial tuple with fixed leading vector `x`, together with its continuous inclusion into
  `Hco`.

## References

* T. Browning and W. Sawin, *A geometric version of the circle method*, Ann. of Math. **191**
  (2020), 893–948, §7.
-/

public section

open Asymptotics Filter Set Topology
open scoped LinearAlgebra.Projectivization

namespace TauCeti

/-! ### The two standard charts of the complex projective line -/

/-- The point `[T : 1]` of the complex projective line, the image of the finite point `T`. -/
noncomputable def finitePoint (T : ℂ) : Projectivization ℂ (Fin 2 → ℂ) :=
  Projectivization.mk ℂ ![T, 1] (fun h ↦ by simpa using congrFun h 1)

/-- The point `[1 : z]` of the complex projective line: for `z ≠ 0` it is `finitePoint (1 / z)`,
and at `z = 0` it is the point at infinity, so `z` is the coordinate `1 / T` there. -/
noncomputable def pointNearInfinity (z : ℂ) : Projectivization ℂ (Fin 2 → ℂ) :=
  Projectivization.mk ℂ ![1, z] (fun h ↦ by simpa using congrFun h 0)

theorem finitePoint_eq_mk (T : ℂ) (h : ![T, 1] ≠ 0) :
    finitePoint T = Projectivization.mk ℂ ![T, 1] h :=
  (rfl)

theorem pointNearInfinity_eq_mk (z : ℂ) (h : ![1, z] ≠ 0) :
    pointNearInfinity z = Projectivization.mk ℂ ![1, z] h :=
  (rfl)

@[simp]
theorem finitePoint_mem_affineOpen (T : ℂ) :
    finitePoint T ∈ Projectivization.affineOpen (K := ℂ) 1 := by
  rw [finitePoint_eq_mk _ (fun h ↦ by simpa using congrFun h 1),
    Projectivization.mk_mem_affineOpen_iff]
  simp

@[simp]
theorem pointNearInfinity_mem_affineOpen (z : ℂ) :
    pointNearInfinity z ∈ Projectivization.affineOpen (K := ℂ) 0 := by
  rw [pointNearInfinity_eq_mk _ (fun h ↦ by simpa using congrFun h 0),
    Projectivization.mk_mem_affineOpen_iff]
  simp

/-- `finitePoint` is the inverse of the standard affine chart at coordinate `1`. -/
theorem finitePoint_eq_affineChart_symm (T : ℂ) :
    finitePoint T = (Projectivization.affineChart (K := ℂ) 1).symm (fun _ ↦ T) := by
  rw [finitePoint_eq_mk _ (fun h ↦ by simpa using congrFun h 1),
    Projectivization.affineChart_symm_apply]
  refine Projectivization.mk_eq_mk_of_eq ?_
  ext i
  fin_cases i <;> simp

/-- `pointNearInfinity` is the inverse of the standard affine chart at coordinate `0`. -/
theorem pointNearInfinity_eq_affineChart_symm (z : ℂ) :
    pointNearInfinity z = (Projectivization.affineChart (K := ℂ) 0).symm (fun _ ↦ z) := by
  rw [pointNearInfinity_eq_mk _ (fun h ↦ by simpa using congrFun h 0),
    Projectivization.affineChart_symm_apply]
  refine Projectivization.mk_eq_mk_of_eq ?_
  ext i
  fin_cases i <;> simp

theorem finitePoint_injective : Function.Injective finitePoint := by
  intro T₁ T₂ h
  have := congrArg (Projectivization.affineChart (K := ℂ) 1) h
  simpa [finitePoint_eq_affineChart_symm] using congrFun this 0

theorem pointNearInfinity_injective : Function.Injective pointNearInfinity := by
  intro z₁ z₂ h
  have := congrArg (Projectivization.affineChart (K := ℂ) 0) h
  simpa [pointNearInfinity_eq_affineChart_symm] using congrFun this 0

theorem isOpenEmbedding_finitePoint : IsOpenEmbedding finitePoint := by
  have hfun : finitePoint =
      (Projectivization.affineChart (K := ℂ) 1).symm ∘ (fun T _ ↦ T) :=
    funext finitePoint_eq_affineChart_symm
  rw [hfun]
  exact (Projectivization.isOpenEmbedding_affineChart_symm 1).comp
    (Homeomorph.funUnique (Fin 1) ℂ).symm.isOpenEmbedding

theorem isOpenEmbedding_pointNearInfinity : IsOpenEmbedding pointNearInfinity := by
  have hfun : pointNearInfinity =
      (Projectivization.affineChart (K := ℂ) 0).symm ∘ (fun z _ ↦ z) :=
    funext pointNearInfinity_eq_affineChart_symm
  rw [hfun]
  exact (Projectivization.isOpenEmbedding_affineChart_symm 0).comp
    (Homeomorph.funUnique (Fin 1) ℂ).symm.isOpenEmbedding

@[fun_prop]
theorem continuous_finitePoint : Continuous finitePoint :=
  isOpenEmbedding_finitePoint.continuous

@[fun_prop]
theorem continuous_pointNearInfinity : Continuous pointNearInfinity :=
  isOpenEmbedding_pointNearInfinity.continuous

/-- On the punctured neighbourhood of infinity, `pointNearInfinity z = finitePoint z⁻¹`. -/
theorem pointNearInfinity_eq_finitePoint_inv {z : ℂ} (hz : z ≠ 0) :
    pointNearInfinity z = finitePoint z⁻¹ := by
  rw [pointNearInfinity_eq_mk _ (fun h ↦ by simpa using congrFun h 0),
    finitePoint_eq_mk _ (fun h ↦ by simpa using congrFun h 1),
    Projectivization.mk_eq_mk_iff']
  refine ⟨z, ?_⟩
  ext i
  fin_cases i <;> simp [hz]

/-- Away from zero, `finitePoint T = pointNearInfinity T⁻¹`. -/
theorem finitePoint_eq_pointNearInfinity_inv {T : ℂ} (hT : T ≠ 0) :
    finitePoint T = pointNearInfinity T⁻¹ := by
  simpa using (pointNearInfinity_eq_finitePoint_inv (inv_ne_zero hT)).symm

/-- Every finite point is distinct from the point at infinity. -/
theorem finitePoint_ne_pointNearInfinity_zero (T : ℂ) :
    finitePoint T ≠ pointNearInfinity 0 := by
  intro h
  have : finitePoint T ∈ Projectivization.affineOpen (K := ℂ) 1 := finitePoint_mem_affineOpen T
  rw [h, pointNearInfinity_eq_mk _ (fun h ↦ by simpa using congrFun h 0)] at this
  simp at this

/-- The range of `finitePoint` is the affine open where the second coordinate is nonzero. -/
theorem range_finitePoint :
    Set.range finitePoint = Projectivization.affineOpen (K := ℂ) 1 := by
  ext p
  constructor
  · rintro ⟨T, rfl⟩
    exact finitePoint_mem_affineOpen T
  · intro hp
    refine ⟨Projectivization.affineChart (K := ℂ) 1 p 0, ?_⟩
    rw [finitePoint_eq_affineChart_symm]
    have hfun : (fun _ : Fin 1 ↦ Projectivization.affineChart (K := ℂ) 1 p 0) =
        Projectivization.affineChart (K := ℂ) 1 p := by
      ext i
      rw [Subsingleton.elim i 0]
    rw [hfun]
    rw [← Projectivization.affineChart_source (K := ℂ) 1] at hp
    exact (Projectivization.affineChart (K := ℂ) 1).left_inv hp

/-- The range of `pointNearInfinity` is the affine open where the first coordinate is nonzero. -/
theorem range_pointNearInfinity :
    Set.range pointNearInfinity = Projectivization.affineOpen (K := ℂ) 0 := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    exact pointNearInfinity_mem_affineOpen z
  · intro hp
    refine ⟨Projectivization.affineChart (K := ℂ) 0 p 0, ?_⟩
    rw [pointNearInfinity_eq_affineChart_symm]
    have hfun : (fun _ : Fin 1 ↦ Projectivization.affineChart (K := ℂ) 0 p 0) =
        Projectivization.affineChart (K := ℂ) 0 p := by
      ext i
      rw [Subsingleton.elim i 0]
    rw [hfun]
    rw [← Projectivization.affineChart_source (K := ℂ) 0] at hp
    exact (Projectivization.affineChart (K := ℂ) 0).left_inv hp

/-- Every point of `ℙ¹(ℂ)` is either `pointNearInfinity 0` or `finitePoint T` for some `T : ℂ`. -/
theorem eq_pointNearInfinity_zero_or_exists_finitePoint (p : Projectivization ℂ (Fin 2 → ℂ)) :
    p = pointNearInfinity 0 ∨ ∃ T, p = finitePoint T := by
  rcases Projectivization.exists_mem_affineOpen p with ⟨i, hi⟩
  match i with
  | 0 =>
    rw [← range_pointNearInfinity] at hi
    obtain ⟨z, rfl⟩ := hi
    rcases eq_or_ne z 0 with rfl | hz
    · exact Or.inl rfl
    · exact Or.inr ⟨z⁻¹, pointNearInfinity_eq_finitePoint_inv hz⟩
  | 1 =>
    rw [← range_finitePoint] at hi
    obtain ⟨T, rfl⟩ := hi
    exact Or.inr ⟨T, rfl⟩

/-- A family `K × ℙ¹(ℂ) → Z` is jointly continuous if its restrictions along `finitePoint` on
`K × ℂ` and along `pointNearInfinity` on `K × ball 0 r` (`r > 0`) are continuous. -/
theorem continuous_uncurry_of_finitePoint_pointNearInfinity
    {K Z : Type*} [TopologicalSpace K] [TopologicalSpace Z]
    {f : K → Projectivization ℂ (Fin 2 → ℂ) → Z}
    (hf₁ : Continuous fun q : K × ℂ ↦ f q.1 (finitePoint q.2))
    {r : ℝ} (hr : 0 < r)
    (hf₀ : ContinuousOn (fun q : K × ℂ ↦ f q.1 (pointNearInfinity q.2))
      (Set.univ ×ˢ Metric.ball 0 r)) :
    Continuous (Function.uncurry f) := by
  let U₁ : Set (K × Projectivization ℂ (Fin 2 → ℂ)) :=
    Set.univ ×ˢ Projectivization.affineOpen (K := ℂ) 1
  let U₀ : Set (K × Projectivization ℂ (Fin 2 → ℂ)) :=
    Set.univ ×ˢ (pointNearInfinity '' Metric.ball 0 r)
  have hU₁ : IsOpen U₁ := isOpen_univ.prod (Projectivization.isOpen_affineOpen 1)
  have hU₀ : IsOpen U₀ := isOpen_univ.prod
    (isOpenEmbedding_pointNearInfinity.isOpenMap _ Metric.isOpen_ball)
  have hcover : U₁ ∪ U₀ = Set.univ := by
    refine eq_univ_of_forall fun ⟨k, p⟩ ↦ ?_
    rcases eq_pointNearInfinity_zero_or_exists_finitePoint p with rfl | ⟨T, rfl⟩
    · exact Or.inr ⟨trivial, ⟨0, Metric.mem_ball_self hr, rfl⟩⟩
    · exact Or.inl ⟨trivial, finitePoint_mem_affineOpen T⟩
  rw [← continuousOn_univ, ← hcover]
  refine ContinuousOn.union_of_isOpen ?_ ?_ hU₁ hU₀
  · let g₁ : K × Projectivization ℂ (Fin 2 → ℂ) → K × ℂ :=
      fun q ↦ (q.1, Projectivization.affineChart (K := ℂ) 1 q.2 0)
    have hg₁ : ContinuousOn g₁ U₁ :=
      continuous_fst.continuousOn.prodMk
        (((continuous_apply 0).continuousOn.comp (Projectivization.continuousOn_affineChart 1)
          (Set.mapsTo_image _ _)).comp continuous_snd.continuousOn Set.mapsTo_snd_prod)
    refine (hf₁.continuousOn.comp hg₁ (Set.mapsTo_univ _ _)).congr fun ⟨k, p⟩ hp ↦ ?_
    obtain ⟨T, hTp⟩ := (range_finitePoint.ge hp.2 : p ∈ Set.range finitePoint)
    rw [← hTp]
    have hT : Projectivization.affineChart (K := ℂ) 1 (finitePoint T) 0 = T := by
      rw [finitePoint_eq_affineChart_symm]
      exact congrFun ((Projectivization.affineChart (K := ℂ) 1).right_inv (by simp)) 0
    simp [g₁, hT]
  · let g₀ : K × Projectivization ℂ (Fin 2 → ℂ) → K × ℂ :=
      fun q ↦ (q.1, Projectivization.affineChart (K := ℂ) 0 q.2 0)
    have hU₀_sub : U₀ ⊆ Set.univ ×ˢ Projectivization.affineOpen (K := ℂ) 0 := by
      refine Set.prod_mono Set.Subset.rfl ?_
      rintro _ ⟨z, _, rfl⟩
      exact pointNearInfinity_mem_affineOpen z
    have hg₀ : ContinuousOn g₀ U₀ :=
      continuous_fst.continuousOn.prodMk
        ((((continuous_apply 0).continuousOn.comp (Projectivization.continuousOn_affineChart 0)
          (Set.mapsTo_image _ _)).comp continuous_snd.continuousOn Set.mapsTo_snd_prod).mono
            hU₀_sub)
    have hmaps : Set.MapsTo g₀ U₀ (Set.univ ×ˢ Metric.ball 0 r) := by
      rintro ⟨k, p⟩ ⟨_, z, hz, hpz⟩
      dsimp at hpz
      have hz0 : Projectivization.affineChart (K := ℂ) 0 (pointNearInfinity z) 0 = z := by
        rw [pointNearInfinity_eq_affineChart_symm]
        exact congrFun ((Projectivization.affineChart (K := ℂ) 0).right_inv (by simp)) 0
      simpa [g₀, ← hpz, hz0] using hz
    refine (hf₀.comp hg₀ hmaps).congr fun ⟨k, p⟩ ⟨_, z, _, hpz⟩ ↦ ?_
    dsimp at hpz
    have hz0 : Projectivization.affineChart (K := ℂ) 0 (pointNearInfinity z) 0 = z := by
      rw [pointNearInfinity_eq_affineChart_symm]
      exact congrFun ((Projectivization.affineChart (K := ℂ) 0).right_inv (by simp)) 0
    simp [g₀, ← hpz, hz0]

/-- A map `ℙ¹(ℂ) → Z` is continuous if its compositions with `finitePoint` and with
`pointNearInfinity` on `ball 0 r` (`r > 0`) are continuous. -/
theorem continuous_of_finitePoint_pointNearInfinity
    {Z : Type*} [TopologicalSpace Z] {f : Projectivization ℂ (Fin 2 → ℂ) → Z}
    (hf₁ : Continuous fun T : ℂ ↦ f (finitePoint T))
    {r : ℝ} (hr : 0 < r)
    (hf₀ : ContinuousOn (fun z : ℂ ↦ f (pointNearInfinity z)) (Metric.ball 0 r)) :
    Continuous f := by
  have hc := continuous_uncurry_of_finitePoint_pointNearInfinity (K := Unit)
    (f := fun _ ↦ f) (hf₁.comp continuous_snd) hr
    (hf₀.comp continuous_snd.continuousOn fun q hq ↦ hq.2)
  exact hc.comp ((continuous_const (y := ())).prodMk continuous_id)

/-! ### The prescribed-germ condition and `Hco` -/

/-- The prescribed-germ condition (BS20 (7.1)) on a continuous map `F` from the complex projective
line to a subset `Y` of `ℙⁿ(ℂ)` whose homogeneous coordinate `0` is the homogenizing one: every
finite point goes to the affine chart `x₀ ≠ 0`, and in the coordinate `z = 1 / T` at infinity `F`
has a homogeneous lift `(z^d + O(z^(d+1)), x + O(z))`. -/
def PrescribedGerm {n : ℕ} (Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))) (d : ℕ)
    (x : Fin n → ℂ) (F : C(Projectivization ℂ (Fin 2 → ℂ), Y)) : Prop :=
  (∀ T : ℂ, (F (finitePoint T)).val.rep 0 ≠ 0) ∧
    ∃ w : ℂ → Fin (n + 1) → ℂ,
      (∀ᶠ z in 𝓝[≠] 0, ∃ hw : w z ≠ 0,
        Projectivization.mk ℂ (w z) hw = (F (pointNearInfinity z)).val) ∧
      (∀ i : Fin n, (fun z ↦ w z i.succ - x i) =O[𝓝[≠] 0] fun z ↦ z) ∧
      (fun z ↦ w z 0 - z ^ d) =O[𝓝[≠] 0] fun z ↦ z ^ (d + 1)

theorem prescribedGerm_iff {n : ℕ} (Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))) (d : ℕ)
    (x : Fin n → ℂ) (F : C(Projectivization ℂ (Fin 2 → ℂ), Y)) :
    PrescribedGerm Y d x F ↔
      (∀ T : ℂ, (F (finitePoint T)).val ∈ Projectivization.affineOpen 0) ∧
        ∃ w : ℂ → Fin (n + 1) → ℂ,
          (∀ᶠ z in 𝓝[≠] 0, ∃ hw : w z ≠ 0,
            Projectivization.mk ℂ (w z) hw = (F (pointNearInfinity z)).val) ∧
          (∀ i : Fin n, (fun z ↦ w z i.succ - x i) =O[𝓝[≠] 0] fun z ↦ z) ∧
          (fun z ↦ w z 0 - z ^ d) =O[𝓝[≠] 0] fun z ↦ z ^ (d + 1) := by
  simp only [PrescribedGerm, Projectivization.mem_affineOpen_iff]

theorem PrescribedGerm.finitePoint_mem_affineOpen {n d : ℕ}
    {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {x : Fin n → ℂ}
    {F : C(Projectivization ℂ (Fin 2 → ℂ), Y)}
    (hF : PrescribedGerm Y d x F) (T : ℂ) :
    (F (finitePoint T)).val ∈ Projectivization.affineOpen 0 :=
  (Projectivization.mem_affineOpen_iff 0 _).2 (hF.1 T)

theorem PrescribedGerm.exists_lift {n d : ℕ}
    {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {x : Fin n → ℂ}
    {F : C(Projectivization ℂ (Fin 2 → ℂ), Y)}
    (hF : PrescribedGerm Y d x F) :
    ∃ w : ℂ → Fin (n + 1) → ℂ,
      (∀ᶠ z in 𝓝[≠] 0, ∃ hw : w z ≠ 0,
        Projectivization.mk ℂ (w z) hw = (F (pointNearInfinity z)).val) ∧
      (∀ i : Fin n, (fun z ↦ w z i.succ - x i) =O[𝓝[≠] 0] fun z ↦ z) ∧
      (fun z ↦ w z 0 - z ^ d) =O[𝓝[≠] 0] fun z ↦ z ^ (d + 1) :=
  hF.2

theorem finCons_ne_zero_of_head {n : ℕ} {a : ℂ} {b : Fin n → ℂ} (ha : a ≠ 0) :
    Fin.cons (α := fun _ ↦ ℂ) a b ≠ 0 :=
  fun h ↦ ha (by simpa using congrFun h 0)

theorem finCons_ne_zero_of_tail {n : ℕ} (a : ℂ) {b : Fin n → ℂ} (hb : b ≠ 0) :
    Fin.cons (α := fun _ ↦ ℂ) a b ≠ 0 :=
  fun h ↦ hb (funext fun i ↦ by simpa using congrFun h i.succ)

/-- When `1 ≤ d` and `x ≠ 0`, continuity of `F` and the prescribed germ at infinity force
`F(∞) = [0 : x]`. -/
theorem PrescribedGerm.apply_pointNearInfinity_zero {n d : ℕ}
    {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {x : Fin n → ℂ}
    {F : C(Projectivization ℂ (Fin 2 → ℂ), Y)}
    (hF : PrescribedGerm Y d x F) (hd : 1 ≤ d) (hx : x ≠ 0) :
    (F (pointNearInfinity 0)).val =
      Projectivization.mk ℂ (Fin.cons 0 x) (finCons_ne_zero_of_tail 0 hx) := by
  obtain ⟨w, hmk, hxi, hw0⟩ := hF.exists_lift
  have hlim_z : Tendsto (fun z : ℂ ↦ z) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
    continuousWithinAt_id
  have hlim_zd : Tendsto (fun z : ℂ ↦ z ^ d) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have hd0 : d ≠ 0 := by omega
    simpa [zero_pow hd0] using ((continuous_pow d).tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  have hlim_zd1 : Tendsto (fun z : ℂ ↦ z ^ (d + 1)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    simpa [zero_pow (Nat.succ_ne_zero d)] using
      ((continuous_pow (d + 1)).tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  have hw0_lim : Tendsto (fun z ↦ w z 0) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have hsub := (hw0.trans_tendsto hlim_zd1).add hlim_zd
    simpa using hsub
  have hwi_lim (i : Fin n) : Tendsto (fun z ↦ w z i.succ) (𝓝[≠] (0 : ℂ)) (𝓝 (x i)) := by
    have hsub := ((hxi i).trans_tendsto hlim_z).add (tendsto_const_nhds (x := x i))
    simpa using hsub
  have hw_lim : Tendsto w (𝓝[≠] (0 : ℂ)) (𝓝 (Fin.cons 0 x)) := by
    rw [tendsto_pi_nhds]
    intro j
    refine Fin.cases ?_ ?_ j
    · simpa using hw0_lim
    · intro i
      simpa using hwi_lim i
  have hF_lim : Tendsto (fun z ↦ (F (pointNearInfinity z)).val) (𝓝[≠] (0 : ℂ))
      (𝓝 (F (pointNearInfinity 0)).val) := by
    have hc : Continuous fun z ↦ (F (pointNearInfinity z)).val :=
      continuous_subtypeVal.comp (F.continuous.comp continuous_pointNearInfinity)
    exact hc.continuousWithinAt
  have hv₀ : Fin.cons (α := fun _ ↦ ℂ) 0 x ≠ 0 := finCons_ne_zero_of_tail 0 hx
  let v₀ : {v : Fin (n + 1) → ℂ // v ≠ 0} := ⟨Fin.cons 0 x, hv₀⟩
  classical
  let u : ℂ → {v : Fin (n + 1) → ℂ // v ≠ 0} := fun z ↦
    if h : w z ≠ 0 then ⟨w z, h⟩ else v₀
  have hnz : ∀ᶠ z in 𝓝[≠] (0 : ℂ), w z ≠ 0 := hmk.mono fun _ h ↦ h.1
  have hu_lim : Tendsto u (𝓝[≠] (0 : ℂ)) (𝓝 v₀) := by
    rw [tendsto_subtype_rng]
    exact hw_lim.congr' (hnz.mono fun z hz ↦ by simp [u, hz])
  have hmk_lim : Tendsto (fun z ↦ Projectivization.mk' ℂ (u z)) (𝓝[≠] (0 : ℂ))
      (𝓝 (Projectivization.mk ℂ (Fin.cons 0 x) hv₀)) := by
    have h := (Projectivization.continuous_mk'
      (K := ℂ) (V := Fin (n + 1) → ℂ)).continuousAt.tendsto.comp hu_lim
    simpa only [Function.comp_def, v₀, Projectivization.mk'_eq_mk] using h
  have hlim_mk : Tendsto (fun z ↦ (F (pointNearInfinity z)).val) (𝓝[≠] (0 : ℂ))
      (𝓝 (Projectivization.mk ℂ (Fin.cons 0 x) hv₀)) := by
    refine hmk_lim.congr' (hmk.mono fun z ⟨hw, h⟩ ↦ ?_)
    simp [u, hw, Projectivization.mk'_eq_mk, h]
  exact tendsto_nhds_unique hF_lim hlim_mk

/-- If `x i₀ ≠ 0` and `1 ≤ d`, every prescribed-germ map sends `∞` into the standard affine open
`affineOpen i₀.succ`. -/
theorem PrescribedGerm.pointNearInfinity_zero_mem_affineOpen_succ {n d : ℕ}
    {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {x : Fin n → ℂ}
    {F : C(Projectivization ℂ (Fin 2 → ℂ), Y)}
    (hF : PrescribedGerm Y d x F) (hd : 1 ≤ d) {i₀ : Fin n} (hi₀ : x i₀ ≠ 0) :
    (F (pointNearInfinity 0)).val ∈ Projectivization.affineOpen i₀.succ := by
  have hx : x ≠ 0 := fun h ↦ hi₀ (by simp [h])
  rw [hF.apply_pointNearInfinity_zero hd hx, Projectivization.mk_mem_affineOpen_iff]
  simpa using hi₀

/-- The compact-open prescribed-germ space `Hco`: maps satisfying `PrescribedGerm` with the
subspace topology of the compact-open topology on `C(ℙ¹(ℂ), Y)`. -/
abbrev Hco {n : ℕ} (Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))) (d : ℕ)
    (x : Fin n → ℂ) : Type :=
  {F : C(Projectivization ℂ (Fin 2 → ℂ), Y) // PrescribedGerm Y d x F}

namespace Hco

variable {n d : ℕ} {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {x : Fin n → ℂ}

@[fun_prop]
theorem continuous_coe :
    Continuous (Subtype.val : Hco Y d x → C(Projectivization ℂ (Fin 2 → ℂ), Y)) :=
  continuous_subtypeVal

@[fun_prop]
theorem continuous_eval :
    Continuous fun p : Hco Y d x × Projectivization ℂ (Fin 2 → ℂ) ↦ p.1.val p.2 :=
  ContinuousEval.continuous_eval.comp (continuous_coe.prodMap continuous_id)

@[fun_prop]
theorem continuous_eval_val :
    Continuous fun p : Hco Y d x × Projectivization ℂ (Fin 2 → ℂ) ↦
      (p.1.val p.2 : Projectivization ℂ (Fin (n + 1) → ℂ)) :=
  continuous_subtypeVal.comp continuous_eval

/-- A family `K → Hco Y d x` is continuous iff its evaluation map on `K × ℙ¹(ℂ)` is jointly
continuous. -/
theorem continuous_iff {K : Type*} [TopologicalSpace K] {γ : K → Hco Y d x} :
    Continuous γ ↔
      Continuous fun q : K × Projectivization ℂ (Fin 2 → ℂ) ↦ (γ q.1).val q.2 := by
  rw [continuous_induced_rng]
  constructor
  · intro h
    exact ContinuousMap.continuous_uncurry_of_continuous ⟨Subtype.val ∘ γ, h⟩
  · intro h
    exact ContinuousMap.continuous_of_continuous_uncurry _ h

/-- Curry a jointly continuous family `K × ℙ¹(ℂ) → Y` whose slices satisfy `PrescribedGerm` into
a continuous map `K → Hco Y d x`. -/
def continuousMapOfCurry {K : Type*} [TopologicalSpace K]
    (f : K → Projectivization ℂ (Fin 2 → ℂ) → Y)
    (hf : Continuous (Function.uncurry f))
    (hg : ∀ k : K, PrescribedGerm Y d x
      ⟨f k, hf.comp (Continuous.prodMk continuous_const continuous_id)⟩) :
    C(K, Hco Y d x) where
  toFun k := ⟨⟨f k, hf.comp (Continuous.prodMk continuous_const continuous_id)⟩, hg k⟩
  continuous_toFun := continuous_iff.2 hf

@[simp]
theorem continuousMapOfCurry_apply {K : Type*} [TopologicalSpace K]
    (f : K → Projectivization ℂ (Fin 2 → ℂ) → Y)
    (hf : Continuous (Function.uncurry f))
    (hg : ∀ k : K, PrescribedGerm Y d x
      ⟨f k, hf.comp (Continuous.prodMk continuous_const continuous_id)⟩)
    (k : K) (p : Projectivization ℂ (Fin 2 → ℂ)) :
    ((continuousMapOfCurry f hf hg k).val p : Y) = f k p :=
  (rfl)

end Hco

/-! ### Polynomial maps with fixed leading vector -/

/-- Evaluation of a polynomial tuple `x_j T^d + ∑_{i < d} a_{i,j} T^i` with fixed leading
vector `x`. -/
def fixedLeadingPolyEval {n : ℕ} (d : ℕ) (x : Fin n → ℂ) (a : Fin d × Fin n → ℂ)
    (T : ℂ) (j : Fin n) : ℂ :=
  x j * T ^ d + ∑ i : Fin d, a (i, j) * T ^ i.val

/-- The homogenized vector `(u₁^d, (x_j u₀^d + ∑_{i < d} a_{i,j} u₀^i u₁^(d - i))_j)` on
`Fin 2 → ℂ`. -/
def fixedLeadingProjVector {n : ℕ} (d : ℕ) (x : Fin n → ℂ) (a : Fin d × Fin n → ℂ)
    (u : Fin 2 → ℂ) : Fin (n + 1) → ℂ :=
  Fin.cons (u 1 ^ d)
    fun j ↦ x j * u 0 ^ d + ∑ i : Fin d, a (i, j) * u 0 ^ i.val * u 1 ^ (d - i.val)

@[simp]
theorem fixedLeadingProjVector_zero {n : ℕ} (d : ℕ) (x : Fin n → ℂ) (a : Fin d × Fin n → ℂ)
    (u : Fin 2 → ℂ) :
    fixedLeadingProjVector d x a u 0 = u 1 ^ d :=
  (rfl)

@[simp]
theorem fixedLeadingProjVector_succ {n : ℕ} (d : ℕ) (x : Fin n → ℂ) (a : Fin d × Fin n → ℂ)
    (u : Fin 2 → ℂ) (j : Fin n) :
    fixedLeadingProjVector d x a u j.succ =
      x j * u 0 ^ d + ∑ i : Fin d, a (i, j) * u 0 ^ i.val * u 1 ^ (d - i.val) :=
  (rfl)

theorem fixedLeadingProjVector_ne_zero {n : ℕ} (d : ℕ) {x : Fin n → ℂ} (hx : x ≠ 0)
    (a : Fin d × Fin n → ℂ) {u : Fin 2 → ℂ} (hu : u ≠ 0) :
    fixedLeadingProjVector d x a u ≠ 0 := by
  intro hzero
  have hu1 : u 1 = 0 := by
    have h0 := congrFun hzero 0
    simp only [fixedLeadingProjVector, Fin.cons_zero, Pi.zero_apply] at h0
    by_contra h
    exact pow_ne_zero d h h0
  have hu0 : u 0 ≠ 0 := by
    intro h
    apply hu
    ext k
    fin_cases k <;> simp [h, hu1]
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hx
  have hj := congrFun hzero j₀.succ
  simp only [fixedLeadingProjVector, Fin.cons_succ, Pi.zero_apply] at hj
  have hsum : ∑ i : Fin d, a (i, j₀) * u 0 ^ i.val * u 1 ^ (d - i.val) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hpos : d - i.val ≠ 0 := by omega
    simp [hu1, zero_pow hpos]
  rw [hsum, add_zero] at hj
  exact mul_ne_zero hj₀ (pow_ne_zero d hu0) hj

theorem fixedLeadingProjVector_smul {n : ℕ} (d : ℕ) (x : Fin n → ℂ) (a : Fin d × Fin n → ℂ)
    (c : ℂ) (u : Fin 2 → ℂ) :
    fixedLeadingProjVector d x a (c • u) = c ^ d • fixedLeadingProjVector d x a u := by
  ext k
  refine Fin.cases ?_ ?_ k
  · simp [fixedLeadingProjVector, mul_pow]
  · intro j
    simp only [fixedLeadingProjVector, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · rw [mul_pow]; ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, mul_pow]
      have hexp : c ^ i.val * c ^ (d - i.val) = c ^ d := by
        rw [← pow_add, Nat.add_sub_of_le i.isLt.le]
      calc a (i, j) * (c ^ i.val * u 0 ^ i.val) * (c ^ (d - i.val) * u 1 ^ (d - i.val))
          = (c ^ i.val * c ^ (d - i.val)) * (a (i, j) * u 0 ^ i.val * u 1 ^ (d - i.val)) := by ring
        _ = c ^ d * (a (i, j) * u 0 ^ i.val * u 1 ^ (d - i.val)) := by rw [hexp]

/-- The projective extension `ℙ¹(ℂ) → ℙⁿ(ℂ)` of a polynomial tuple with fixed leading vector
`x` (`x ≠ 0`). -/
noncomputable def fixedLeadingProjMap {n : ℕ} (d : ℕ) {x : Fin n → ℂ} (hx : x ≠ 0)
    (a : Fin d × Fin n → ℂ) :
    Projectivization ℂ (Fin 2 → ℂ) → Projectivization ℂ (Fin (n + 1) → ℂ) :=
  Projectivization.lift
    (fun u ↦ Projectivization.mk ℂ (fixedLeadingProjVector d x a u.val)
      (fixedLeadingProjVector_ne_zero d hx a u.property))
    (fun u v c h ↦ by
      have hvec : fixedLeadingProjVector d x a u.val =
          c ^ d • fixedLeadingProjVector d x a v.val := by
        rw [h, fixedLeadingProjVector_smul]
      exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨c ^ d, hvec.symm⟩)

@[simp]
theorem fixedLeadingProjMap_mk {n : ℕ} (d : ℕ) {x : Fin n → ℂ} (hx : x ≠ 0)
    (a : Fin d × Fin n → ℂ) {u : Fin 2 → ℂ} (hu : u ≠ 0) :
    fixedLeadingProjMap d hx a (Projectivization.mk ℂ u hu) =
      Projectivization.mk ℂ (fixedLeadingProjVector d x a u)
        (fixedLeadingProjVector_ne_zero d hx a hu) :=
  (rfl)

theorem fixedLeadingProjMap_finitePoint {n : ℕ} (d : ℕ) {x : Fin n → ℂ} (hx : x ≠ 0)
    (a : Fin d × Fin n → ℂ) (T : ℂ) :
    fixedLeadingProjMap d hx a (finitePoint T) =
      Projectivization.mk ℂ (Fin.cons 1 (fixedLeadingPolyEval d x a T))
        (finCons_ne_zero_of_head one_ne_zero) := by
  rw [finitePoint_eq_mk _ (fun h ↦ by simpa using congrFun h 1), fixedLeadingProjMap_mk]
  refine Projectivization.mk_eq_mk_of_eq ?_
  ext k
  refine Fin.cases ?_ ?_ k
  · simp [fixedLeadingProjVector]
  · intro j
    simp [fixedLeadingProjVector, fixedLeadingPolyEval]

theorem fixedLeadingNearInfVec_ne_zero {n : ℕ} (d : ℕ) {x : Fin n → ℂ}
    (hx : x ≠ 0) (a : Fin d × Fin n → ℂ) (z : ℂ) :
    Fin.cons (α := fun _ ↦ ℂ) (z ^ d)
      (fun j ↦ x j + ∑ i : Fin d, a (i, j) * z ^ (d - i.val)) ≠ 0 := by
  by_cases hz : z = 0
  · subst hz
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact finCons_ne_zero_of_head (by simp)
    · have h0 : Fin.cons (α := fun _ ↦ ℂ) (0 ^ d : ℂ)
          (fun j ↦ x j + ∑ i : Fin d, a (i, j) * 0 ^ (d - i.val)) =
          Fin.cons (α := fun _ ↦ ℂ) 0 x := by
        ext k
        refine Fin.cases ?_ ?_ k
        · simp [zero_pow (by omega : d ≠ 0)]
        · intro j
          have hsum : ∑ i : Fin d, a (i, j) * (0 : ℂ) ^ (d - i.val) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by simp [zero_pow (by omega : d - i.val ≠ 0)]
          simp [hsum]
      rw [h0]
      exact finCons_ne_zero_of_tail 0 hx
  · exact finCons_ne_zero_of_head (pow_ne_zero d hz)

theorem fixedLeadingProjMap_pointNearInfinity {n : ℕ} (d : ℕ) {x : Fin n → ℂ} (hx : x ≠ 0)
    (a : Fin d × Fin n → ℂ) (z : ℂ) :
    fixedLeadingProjMap d hx a (pointNearInfinity z) =
      Projectivization.mk ℂ
        (Fin.cons (z ^ d) fun j ↦ x j + ∑ i : Fin d, a (i, j) * z ^ (d - i.val))
        (fixedLeadingNearInfVec_ne_zero d hx a z) := by
  rw [pointNearInfinity_eq_mk _ (fun h ↦ by simpa using congrFun h 0), fixedLeadingProjMap_mk]
  refine Projectivization.mk_eq_mk_of_eq ?_
  ext k
  refine Fin.cases ?_ ?_ k
  · simp [fixedLeadingProjVector]
  · intro j
    simp [fixedLeadingProjVector]

@[simp]
theorem fixedLeadingProjMap_pointNearInfinity_zero {n d : ℕ} (hd : 1 ≤ d) {x : Fin n → ℂ}
    (hx : x ≠ 0) (a : Fin d × Fin n → ℂ) :
    fixedLeadingProjMap d hx a (pointNearInfinity 0) =
      Projectivization.mk ℂ (Fin.cons 0 x) (finCons_ne_zero_of_tail 0 hx) := by
  rw [fixedLeadingProjMap_pointNearInfinity]
  refine Projectivization.mk_eq_mk_of_eq ?_
  ext k
  refine Fin.cases ?_ ?_ k
  · simp [zero_pow (by omega : d ≠ 0)]
  · intro j
    have hsum : ∑ i : Fin d, a (i, j) * (0 : ℂ) ^ (d - i.val) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [zero_pow (by omega : d - i.val ≠ 0)]
    simp [hsum]

/-- Joint continuity of `fixedLeadingProjMap` in the coefficients `a` and projective point `p`. -/
@[fun_prop]
theorem continuous_fixedLeadingProjMap {n : ℕ} (d : ℕ) {x : Fin n → ℂ} (hx : x ≠ 0) :
    Continuous fun q : (Fin d × Fin n → ℂ) × Projectivization ℂ (Fin 2 → ℂ) ↦
      fixedLeadingProjMap d hx q.1 q.2 := by
  have hq : IsOpenQuotientMap
      (Prod.map id (Projectivization.mk' ℂ) :
        (Fin d × Fin n → ℂ) × {u : Fin 2 → ℂ // u ≠ 0} →
          (Fin d × Fin n → ℂ) × Projectivization ℂ (Fin 2 → ℂ)) :=
    IsOpenQuotientMap.id.prodMap Projectivization.isOpenQuotientMap_mk'
  refine hq.isQuotientMap.continuous_iff.2 ?_
  have hvec : Continuous fun p : (Fin d × Fin n → ℂ) × {u : Fin 2 → ℂ // u ≠ 0} ↦
      fixedLeadingProjVector d x p.1 p.2.val := by
    refine continuous_pi fun k ↦ ?_
    refine Fin.cases ?_ ?_ k
    · exact (((continuous_apply 1).comp continuous_subtypeVal).comp continuous_snd).pow d
    · intro j
      simp only [fixedLeadingProjVector, Fin.cons_succ]
      refine Continuous.add ?_ ?_
      · exact continuous_const.mul
          ((((continuous_apply 0).comp continuous_subtypeVal).comp continuous_snd).pow d)
      · refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
        refine Continuous.mul ?_ ?_
        · refine Continuous.mul ?_ ?_
          · exact (continuous_apply (i, j)).comp continuous_fst
          · exact (((continuous_apply 0).comp continuous_subtypeVal).comp continuous_snd).pow
              i.val
        · exact (((continuous_apply 1).comp continuous_subtypeVal).comp continuous_snd).pow
            (d - i.val)
  refine (Projectivization.continuous_mk hvec fun p ↦
    fixedLeadingProjVector_ne_zero d hx p.1 p.2.property).congr fun p ↦ ?_
  simp [Projectivization.mk'_eq_mk]

/-- Every polynomial map with fixed leading vector satisfies `PrescribedGerm`. -/
theorem prescribedGerm_fixedLeadingProjMap {n : ℕ} (d : ℕ) {x : Fin n → ℂ} (hx : x ≠ 0)
    (Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))) (a : Fin d × Fin n → ℂ)
    (hY : ∀ p, fixedLeadingProjMap d hx a p ∈ Y) :
    PrescribedGerm Y d x
      ⟨fun p ↦ ⟨fixedLeadingProjMap d hx a p, hY p⟩,
        ((continuous_fixedLeadingProjMap d hx).comp
          (Continuous.prodMk continuous_const continuous_id)).subtype_mk hY⟩ := by
  refine ⟨fun T ↦ ?_, ?_⟩
  · have hmem : fixedLeadingProjMap d hx a (finitePoint T) ∈ Projectivization.affineOpen 0 := by
      rw [fixedLeadingProjMap_finitePoint, Projectivization.mk_mem_affineOpen_iff]
      simp
    exact (Projectivization.mem_affineOpen_iff 0 _).1 hmem
  · refine ⟨fun z ↦ Fin.cons (α := fun _ ↦ ℂ) (z ^ d)
        fun j ↦ x j + ∑ i : Fin d, a (i, j) * z ^ (d - i.val), ?_, ?_, ?_⟩
    · refine Eventually.of_forall fun z ↦
        ⟨fixedLeadingNearInfVec_ne_zero d hx a z,
          (fixedLeadingProjMap_pointNearInfinity d hx a z).symm⟩
    · intro j
      simp only [Fin.cons_succ, add_sub_cancel_left]
      refine IsBigO.fun_sum fun i _ ↦ ?_
      have hk : 1 ≤ d - i.val := by omega
      obtain ⟨k, hk'⟩ := Nat.exists_eq_add_of_le' hk
      have hpow : (fun z : ℂ ↦ z ^ (d - i.val)) =O[𝓝[≠] (0 : ℂ)] fun z ↦ z := by
        have ht : Tendsto (fun z : ℂ ↦ z ^ k) (𝓝[≠] (0 : ℂ)) (𝓝 ((0 : ℂ) ^ k)) :=
          ((continuous_pow k).tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
        simpa [hk', pow_add, pow_one] using
          (ht.isBigO_one ℂ).mul (Asymptotics.isBigO_refl (fun z : ℂ ↦ z) _)
      simpa [mul_assoc] using (Asymptotics.isBigO_const_mul_self (a (i, j))
        (fun z : ℂ ↦ z ^ (d - i.val)) (𝓝[≠] (0 : ℂ))).trans hpow
    · simpa using (Asymptotics.isBigO_zero (fun z : ℂ ↦ z ^ (d + 1)) (𝓝[≠] (0 : ℂ)))

/-- The continuous polynomial-map inclusion into `Hco Y d x` on the locus of coefficient tuples
whose projective map lands in `Y`. -/
noncomputable def fixedLeadingPolyInclusion {n : ℕ} (d : ℕ) {x : Fin n → ℂ} (hx : x ≠ 0)
    (Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))) :
    C({a : Fin d × Fin n → ℂ // ∀ p, fixedLeadingProjMap d hx a p ∈ Y}, Hco Y d x) :=
  Hco.continuousMapOfCurry
    (fun a p ↦ ⟨fixedLeadingProjMap d hx a.val p, a.property p⟩)
    (((continuous_fixedLeadingProjMap d hx).comp
      (continuous_subtypeVal.prodMap continuous_id)).subtype_mk
        fun (q : {a : Fin d × Fin n → ℂ // ∀ p, fixedLeadingProjMap d hx a p ∈ Y} ×
          Projectivization ℂ (Fin 2 → ℂ)) ↦ q.1.property q.2)
    (fun a ↦ prescribedGerm_fixedLeadingProjMap d hx Y a.val a.property)

@[simp]
theorem fixedLeadingPolyInclusion_apply {n : ℕ} (d : ℕ) {x : Fin n → ℂ} (hx : x ≠ 0)
    (Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ)))
    (a : {a : Fin d × Fin n → ℂ // ∀ p, fixedLeadingProjMap d hx a p ∈ Y})
    (p : Projectivization ℂ (Fin 2 → ℂ)) :
    ((fixedLeadingPolyInclusion d hx Y a).val p : Projectivization ℂ (Fin (n + 1) → ℂ)) =
      fixedLeadingProjMap d hx a.val p :=
  (rfl)

end TauCeti
