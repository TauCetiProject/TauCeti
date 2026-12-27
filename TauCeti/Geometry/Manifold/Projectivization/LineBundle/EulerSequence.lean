/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Sum
public import TauCeti.Geometry.Manifold.Projectivization.MFDeriv
import TauCeti.Geometry.Manifold.Projectivization.VectorField

/-!
# The Euler sequence of complex projective space

The middle bundle is the ordered sum of the tautological dual line, with one summand for each
homogeneous coordinate. The radial injection sends a scalar to the normalized representative times
that scalar. The quotient is the differential of the homogeneous projection, interpreted in the
preferred chart of the middle bundle.

## Reference

J.-P. Demailly, *Complex Analytic and Differential Geometry*, author edition, Chapter V,
§15.A, (15.3) and Proposition (15.7), pp. 278–279.
-/

public noncomputable section

open Bundle Function Submodule
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization

namespace Projectivization

variable {n : ℕ}

/-- The middle term of the Euler sequence: one copy of the dual tautological line for each
homogeneous coordinate, in coordinate order. -/
abbrev eulerMiddle (n : ℕ) :=
  twistSumCore (𝕜 := ℂ) (n := n) (fun _ : Fin (n + 1) ↦ (1 : ℤ))

/-- The homogeneous representative whose coordinate is one in the preferred bundle chart. -/
def eulerRepresentative (x : ℙ ℂ (Fin (n + 1) → ℂ)) : Fin (n + 1) → ℂ :=
  (x.rep ((eulerMiddle n).indexAt x))⁻¹ • x.rep

private theorem rep_eulerIndex_ne_zero (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    x.rep ((eulerMiddle n).indexAt x) ≠ 0 :=
  (mem_affineOpen_iff _ x).mp (mem_affineOpen_twistSumCore_indexAt _ x)

private theorem eulerRepresentative_apply_index (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    eulerRepresentative x ((eulerMiddle n).indexAt x) = 1 := by
  exact inv_mul_cancel₀ (rep_eulerIndex_ne_zero x)

/-- The normalized representative of a projective point is nonzero. -/
theorem eulerRepresentative_ne_zero (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    eulerRepresentative x ≠ 0 := by
  intro h
  have h' := congr_fun h ((eulerMiddle n).indexAt x)
  rw [eulerRepresentative_apply_index, Pi.zero_apply] at h'
  exact one_ne_zero h'

/-- At a projective point, the radial injection into the middle term of the Euler sequence. -/
def eulerRadial (x : ℙ ℂ (Fin (n + 1) → ℂ)) : ℂ →L[ℂ] (eulerMiddle n).Fiber x :=
  ContinuousLinearMap.toSpanSingleton ℂ (eulerRepresentative x)

/-- The radial map multiplies the normalized representative by the input scalar. -/
theorem eulerRadial_apply (x : ℙ ℂ (Fin (n + 1) → ℂ)) (c : ℂ) :
    (eulerRadial x c : Fin (n + 1) → ℂ) = c • eulerRepresentative x := by
  rfl

/-- At a projective point, the Euler quotient from the middle term to the native tangent. -/
def eulerQuotient (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    (eulerMiddle n).Fiber x →L[ℂ] TangentSpace 𝓘(ℂ, Fin n → ℂ) x :=
  mfderivMk (eulerRepresentative x)

/-- The quotient applies the projectivization derivative at the preferred representative. -/
theorem eulerQuotient_apply (x : ℙ ℂ (Fin (n + 1) → ℂ)) (a : (eulerMiddle n).Fiber x) :
    eulerQuotient x a = mfderivMk (eulerRepresentative x) a := by
  rfl

/-- The radial injection into the Euler middle term is injective in each fibre. -/
theorem injective_eulerRadial (x : ℙ ℂ (Fin (n + 1) → ℂ)) : Injective (eulerRadial x) := by
  intro a b h
  have h' := congr_fun h ((eulerMiddle n).indexAt x)
  change a * eulerRepresentative x ((eulerMiddle n).indexAt x) =
    b * eulerRepresentative x ((eulerMiddle n).indexAt x) at h'
  simpa only [eulerRepresentative_apply_index, mul_one] using h'

/-- The Euler quotient is onto the native tangent at each projective point. -/
theorem surjective_eulerQuotient (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    Surjective (eulerQuotient x) :=
  surjective_mfderivMk (eulerRepresentative_ne_zero x)

/-- The image of the radial injection is the kernel of the Euler quotient. -/
theorem exact_eulerRadial_eulerQuotient (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    (eulerRadial x).toLinearMap.range = (eulerQuotient x).toLinearMap.ker := by
  change (ContinuousLinearMap.toSpanSingleton ℂ (eulerRepresentative x)).toLinearMap.range =
    (mfderivMk (eulerRepresentative x)).toLinearMap.ker
  rw [ker_mfderivMk (eulerRepresentative_ne_zero x)]
  exact LinearMap.range_toSpanSingleton (R := ℂ) _

/-- The chart-normalized representative is obtained by weight-one transport of the
preferred representative. -/
theorem insertNth_affineChart_eq_twist_smul
    {x : ℙ ℂ (Fin (n + 1) → ℂ)} {j : Fin (n + 1)} (hj : x ∈ affineOpen j) :
    j.insertNth (α := fun _ ↦ ℂ) 1 (affineChart j x) =
      twistTransition 1 ((eulerMiddle n).indexAt x) j x • eulerRepresentative x := by
  have hj' := (mem_affineOpen_iff j x).mp hj
  have hpreferred := rep_eulerIndex_ne_zero x
  funext l
  rw [← rep_div_rep_eq_insertNth_affineChart l hj]
  simp only [twistTransition_def, zpow_one, eulerRepresentative, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- In a standard affine chart the radial injection has the normalized homogeneous
representative as its coefficient. -/
theorem eulerRadial_localTriv {x : ℙ ℂ (Fin (n + 1) → ℂ)} {j : Fin (n + 1)}
    (hj : x ∈ affineOpen j) (a : ℂ) :
    ((eulerMiddle n).localTriv j ⟨x, eulerRadial x a⟩).2 =
      a • j.insertNth (α := fun _ ↦ ℂ) 1 (affineChart j x) := by
  funext l
  rw [twistSumCore_localTriv_apply_snd, insertNth_affineChart_eq_twist_smul hj]
  change twistTransition 1 ((eulerMiddle n).indexAt x) j x * (a * eulerRepresentative x l) =
    a * (twistTransition 1 ((eulerMiddle n).indexAt x) j x * eulerRepresentative x l)
  exact mul_left_comm _ _ _

/-- The Euler radial injection is holomorphic as a map of total spaces. -/
theorem contMDiff_eulerRadial :
    ContMDiff (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ)) (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ)) ω
      (fun p : ℙ ℂ (Fin (n + 1) → ℂ) × ℂ ↦
        TotalSpace.mk' (Fin (n + 1) → ℂ) (E := (eulerMiddle n).Fiber) p.1 (eulerRadial p.1 p.2)) := by
  intro p
  let j := (eulerMiddle n).indexAt p.1
  have hU := (isOpen_affineOpen j).mem_nhds (mem_affineOpen_twistSumCore_indexAt _ p.1)
  have hbase : ContMDiffAt (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, Fin n → ℂ) ω Prod.fst p :=
    contMDiffAt_fst
  have hnorm := ((contMDiffOn_insertNth_affineChart j ω).contMDiffAt hU).comp p hbase
  have hsmooth := (contMDiffAt_snd (p := p)).smul hnorm
  refine Bundle.contMDiffAt_totalSpace_iff.2 ⟨hbase, hsmooth.congr_of_eventuallyEq ?_⟩
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hU] with q hq
  change ((eulerMiddle n).localTriv j ⟨q.1, eulerRadial q.1 q.2⟩).2 =
    q.2 • j.insertNth (α := fun _ ↦ ℂ) 1 (affineChart j q.1)
  exact eulerRadial_localTriv hq q.2

/-- The quotient expressed in another standard chart is still the derivative of the same
projectivization map. The tangent is in the native fibre at `x`. -/
theorem eulerQuotient_localTriv {x : ℙ ℂ (Fin (n + 1) → ℂ)} {j : Fin (n + 1)}
    (hj : x ∈ affineOpen j) (a : (eulerMiddle n).Fiber x) :
    eulerQuotient x a =
      mfderivMk (j.insertNth (α := fun _ ↦ ℂ) 1 (affineChart j x))
        (((eulerMiddle n).localTriv j ⟨x, a⟩).2) := by
  have htwist : twistTransition 1 ((eulerMiddle n).indexAt x) j x ≠ 0 := by
    rw [twistTransition_def, zpow_one]
    exact div_ne_zero (rep_eulerIndex_ne_zero x) ((mem_affineOpen_iff j x).mp hj)
  have hcoord : ((eulerMiddle n).localTriv j ⟨x, a⟩).2 =
      twistTransition 1 ((eulerMiddle n).indexAt x) j x • (a : Fin (n + 1) → ℂ) := by
    funext l
    exact twistSumCore_localTriv_apply_snd _ j x a l
  rw [eulerQuotient, insertNth_affineChart_eq_twist_smul hj, hcoord]
  exact (mfderivMk_smul_smul (eulerRepresentative_ne_zero x) htwist a).symm

/-- The Euler quotient is holomorphic as a map to the native tangent bundle. -/
theorem contMDiff_eulerQuotient :
    ContMDiff (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ))
      (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin n → ℂ)) ω
      (fun p : TotalSpace (Fin (n + 1) → ℂ) (eulerMiddle n).Fiber ↦
        TotalSpace.mk' (Fin n → ℂ) (E := TangentSpace 𝓘(ℂ, Fin n → ℂ)) p.proj
          (eulerQuotient p.proj p.snd)) := by
  intro p
  let j := (eulerMiddle n).indexAt p.proj
  have hU := (isOpen_affineOpen j).mem_nhds (mem_affineOpen_twistSumCore_indexAt _ p.proj)
  have hid := (Bundle.contMDiffAt_totalSpace_iff (n := ω) (IB := 𝓘(ℂ, Fin n → ℂ))
    (IM := 𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ))
    (f := fun q : TotalSpace (Fin (n + 1) → ℂ) (eulerMiddle n).Fiber ↦ q)
    (x₀ := p)).1 contMDiffAt_id
  have hF := ((contMDiffOn_insertNth_affineChart j ω).contMDiffAt hU).comp p hid.1
  have hproj := hid.1.continuousAt
  have hm : ∀ᶠ q in 𝓝 p, q.proj ∈ affineOpen j := hproj.preimage_mem_nhds hU
  have hf : ∀ᶠ q in 𝓝 p, ∃ h : j.insertNth (α := fun _ ↦ ℂ) 1
      (affineChart j q.proj) ≠ 0, q.proj = mk ℂ _ h := by
    filter_upwards [hm] with q hq
    exact ⟨Fin.insertNth_one_ne_zero j _, (mk_insertNth_affineChart hq).symm⟩
  refine (contMDiffAt_totalSpaceMk_mfderivMk_of_eventually_eq_mk hF hid.2 hf)
    |>.congr_of_eventuallyEq ?_
  filter_upwards [hm] with q hq
  exact congrArg (TotalSpace.mk' (Fin n → ℂ) (E := TangentSpace 𝓘(ℂ, Fin n → ℂ)) q.proj)
    (eulerQuotient_localTriv hq q.snd)

/-- In normalized coordinates the native Euler quotient sends the middle fibre coordinate
`a` to the tangent with components `a (j.succAbove k) - v (j.succAbove k) * a j`. -/
theorem mfderiv_affineChart_eulerQuotient_apply {x : ℙ ℂ (Fin (n + 1) → ℂ)} {j : Fin (n + 1)}
    (hj : x ∈ affineOpen j) (a : (eulerMiddle n).Fiber x) (k : Fin n) :
    mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (affineChart (K := ℂ) j) x
        (eulerQuotient x a) k =
      (((eulerMiddle n).localTriv j ⟨x, a⟩).2) (j.succAbove k) -
        affineChart j x k * (((eulerMiddle n).localTriv j ⟨x, a⟩).2) j := by
  have h := mfderiv_affineChart_mfderivMk_apply
    (i := j) (Fin.insertNth_one_ne_zero j (affineChart (K := ℂ) j x))
      (by simp) (((eulerMiddle n).localTriv j ⟨x, a⟩).2) k
  rw [mk_insertNth_affineChart hj] at h
  rw [eulerQuotient_localTriv hj]
  simpa only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, inv_one, one_pow,
    one_mul] using h

/-- Native tangent coordinates on two affine opens are related by the derivative of the
projective change of coordinates. -/
theorem mfderiv_affineChart_transition {x : ℙ ℂ (Fin (n + 1) → ℂ)} {i j : Fin (n + 1)}
    (hi : x ∈ affineOpen i) (hj : x ∈ affineOpen j) :
    mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (affineChart j) x =
      (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
        (affineChart j ∘ (affineChart i).symm) (affineChart i x)).comp
        (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (affineChart i) x) := by
  have hlocal : (affineChart j ∘ (affineChart i).symm) ∘ affineChart i =ᶠ[𝓝 x]
      (affineChart j : ℙ ℂ (Fin (n + 1) → ℂ) → Fin n → ℂ) := by
    filter_upwards [(isOpen_affineOpen i).mem_nhds hi] with y hy
    have hy' : y ∈ (affineChart (K := ℂ) i).source := by rwa [affineChart_source]
    exact congrArg (affineChart j) ((affineChart i).left_inv hy')
  have hix : (affineChart (K := ℂ) i).symm (affineChart i x) = x := by
    exact (affineChart i).left_inv (by rwa [affineChart_source])
  have hdi := ((contMDiffOn_affineChart (𝕜 := ℂ) i 1).contMDiffAt
    ((isOpen_affineOpen i).mem_nhds hi)).mdifferentiableAt one_ne_zero
  have hdj := ((contMDiffOn_affineChart (𝕜 := ℂ) j 1).contMDiffAt
    ((isOpen_affineOpen j).mem_nhds hj)).mdifferentiableAt one_ne_zero
  have hds := ((contMDiff_affineChart_symm (𝕜 := ℂ) i 1).contMDiffAt
    (x := affineChart i x)).mdifferentiableAt one_ne_zero
  have hd := (hix ▸ hdj).comp (affineChart i x) hds
  have hchain := hd.hasMFDerivAt.comp x hdi.hasMFDerivAt
  rw [(hchain.congr_of_eventuallyEq hlocal.symm).mfderiv]
  rfl

end Projectivization
