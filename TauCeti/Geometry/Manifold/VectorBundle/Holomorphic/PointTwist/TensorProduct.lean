/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TensorProduct.Associator
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.TensorProduct

/-!
# A point twist as a tensor product with the point line

For either sign, tensoring a vector bundle with the signed twist of the trivial complex line
identifies each fibre with that of the signed point twist of the vector bundle. In local
coordinates the identification sends a pure tensor to the scalar multiple of its vector.
The comparison is a diffeomorphism for every differentiability order, including the analytic
order. For the negative sign the square with the inclusions commutes on every tensor. The
once-twisted trivial line is the line of a singleton signed divisor in `TauCeti.divisorCore`.

More generally, twisting a tensor product is twisting its second factor:
`(E ⊗ L)(±x) ≅ E ⊗ L(±x)` for vector bundles `E` and `L` of finite rank
(`TauCeti.tensorSignedPointTwistEquiv`, `TauCeti.contMDiff_tensorSignedPointTwistEquiv`).

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, §16.
-/

public noncomputable section

open Bundle Set
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {E : X → Type*} [TopologicalSpace (TotalSpace F E)] [∀ z, TopologicalSpace (E z)]
  [FiberBundle F E] [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)] [VectorBundle ℂ F E]

local notation "PointLine" => signedPointTwistCore ℂ (Bundle.Trivial X ℂ)
local notation "Twist" => signedPointTwistCore F E
local notation "PF" => ProjectiveTensor ℂ F ℂ

variable (F E) in
/-- The tensor of a fibre of `E` with the signed point line identifies with the corresponding
fibre of the signed point twist of `E`. -/
def signedPointTwistTensorEquiv (x : X) (s : Bool) (z : X) :
    (E z ⊗[ℂ] (PointLine x s).Fiber z) ≃ₗ[ℂ] (Twist x s).Fiber z :=
  (TensorProduct.rid ℂ (E z)).trans
    ((trivializationAt F E z).linearEquivAt ℂ z (mem_baseSet_trivializationAt F E z))

/-- On pure tensors the point-twist identification multiplies the coordinate by the line factor. -/
@[simp] theorem signedPointTwistTensorEquiv_tmul (x : X) (s : Bool) (z : X) (v : E z) (c : ℂ) :
    signedPointTwistTensorEquiv F E x s z (v ⊗ₜ[ℂ] (c : (PointLine x s).Fiber z)) =
      c • (trivializationAt F E z ⟨z, v⟩).2 := by
  let e := (trivializationAt F E z).linearEquivAt ℂ z (mem_baseSet_trivializationAt F E z)
  exact (congrArg e (TensorProduct.rid_tmul v c)).trans (map_smul e c v)

/-- The inverse comparison takes the vector in its preferred frame and tensors it with the
unit coordinate of the signed point line. -/
@[simp] theorem signedPointTwistTensorEquiv_symm_apply (x : X) (s : Bool) (z : X)
    (w : (Twist x s).Fiber z) :
    (signedPointTwistTensorEquiv F E x s z).symm w =
      TensorProduct.tmul (N := (PointLine x s).Fiber z) ℂ
        ((trivializationAt F E z).symm z w) (1 : ℂ) :=
  TensorProduct.rid_symm_apply ((trivializationAt F E z).symm z w)

/-- The inclusion of the negative point twist, under the tensor comparison, contracts the
point-line factor by its inclusion into the trivial line. -/
theorem pointTwistDiv_comp_signedPointTwistTensorEquiv (x z : X) :
    (pointTwistDiv F E x z).toLinearMap.comp
        (signedPointTwistTensorEquiv F E x false z).toLinearMap =
      (TensorProduct.rid ℂ (E z)).toLinearMap.comp
        (TensorProduct.map LinearMap.id
          (pointTwistDiv ℂ (Bundle.Trivial X ℂ) x z).toLinearMap) := by
  apply TensorProduct.ext'
  intro v c
  -- The point-line core has model ℂ, so its inclusion in the trivial line is a scalar map.
  change ℂ at c
  let d : ℂ →ₗ[ℂ] ℂ := (pointTwistDiv ℂ (Bundle.Trivial X ℂ) x z).toLinearMap
  calc
    _ = pointTwistDiv F E x z (c • (trivializationAt F E z ⟨z, v⟩).2) :=
      congrArg (pointTwistDiv F E x z) (signedPointTwistTensorEquiv_tmul x false z v c)
    _ = pointTwistDiv ℂ (Bundle.Trivial X ℂ) x z c • v := by
      by_cases hz : z = x
      · subst z
        simp
      · rw [map_smul]
        simp only [pointTwistDiv_apply_of_ne hz,
          Trivialization.symm_apply_apply_mk _ (mem_baseSet_trivializationAt F E z),
          Bundle.Trivial.eq_trivialization X ℂ (trivializationAt ℂ (Bundle.Trivial X ℂ) z),
          Bundle.Trivial.trivialization_symm_apply]
    _ = TensorProduct.rid ℂ (E z) (TensorProduct.map LinearMap.id d (v ⊗ₜ[ℂ] c)) := by
      simp only [TensorProduct.map_tmul, TensorProduct.rid_tmul, LinearMap.id_apply]
      rfl

private theorem signedPointTwistTensorEquiv_chart_tmul {x a z : X} {s : Bool}
    (hzE : z ∈ (trivializationAt F E a).baseSet)
    (v : E z) (c : ℂ) :
    (trivializationAt F (Twist x s).Fiber a ⟨z, signedPointTwistTensorEquiv F E x s z
        (v ⊗ₜ[ℂ] (c : (PointLine x s).Fiber z))⟩).2 =
      (trivializationAt ℂ (PointLine x s).Fiber a ⟨z, c⟩).2 •
        (trivializationAt F E a ⟨z, v⟩).2 := by
  classical
  have hL : (trivializationAt ℂ (Bundle.Trivial X ℂ) z).coordChangeL ℂ
      (trivializationAt ℂ (Bundle.Trivial X ℂ) a) z c = c :=
    Trivialization.coordChangeL_apply' _ _ ⟨mem_univ z, mem_univ z⟩ c
  rw [signedPointTwistTensorEquiv_tmul, signedPointTwistCore_trivializationAt_smul hzE,
    signedPointTwistCore_trivializationAt, signedPointTwistCore_localTriv_apply]
  simp only [hL, smul_eq_mul]

section Smooth

variable [FiniteDimensional ℂ F] {x : X} {s : Bool}
  [∀ z, TopologicalSpace (E z ⊗[ℂ] (signedPointTwistCore ℂ (Bundle.Trivial X ℂ) x s).Fiber z)]
  [∀ z, IsModuleTopology ℂ (E z ⊗[ℂ] (signedPointTwistCore ℂ (Bundle.Trivial X ℂ) x s).Fiber z)]

local notation "TensorFibres" => (fun z : X ↦ E z ⊗[ℂ] VectorBundleCore.Fiber (PointLine x s) z)

/-- In the preferred charts the tensor comparison acts by the scalar right unitor. -/
theorem trivializationAt_signedPointTwistTensorEquiv {a z : X}
    (hz : z ∈ (trivializationAt PF TensorFibres a).baseSet)
    (w : TensorFibres z) :
    (trivializationAt F (Twist x s).Fiber a ⟨z, signedPointTwistTensorEquiv F E x s z w⟩).2 =
      ProjectiveTensor.rid ℂ F (trivializationAt PF TensorFibres a ⟨z, w⟩).2 := by
  refine trivializationAt_tensorProduct_eq_rid_of_tmul hz
    (fun t ↦ (trivializationAt F (Twist x s).Fiber a
      ⟨z, signedPointTwistTensorEquiv F E x s z t⟩).2) ?_ w
  rw [tensorProduct_trivializationAt_baseSet] at hz
  exact signedPointTwistTensorEquiv_chart_tmul (x := x) (s := s) hz.1

variable (F E x s) in
/-- Tensoring by the signed point line gives the signed point twist, by a fibrewise complex-linear
diffeomorphism in every regularity class, including the analytic class. -/
def signedPointTwistTensorDiffeomorph {n : ℕ∞ω} :
    TotalSpace PF TensorFibres ≃ₘ^n⟮𝓘(ℂ).prod 𝓘(ℂ, PF), 𝓘(ℂ).prod 𝓘(ℂ, F)⟯
      TotalSpace F (Twist x s).Fiber where
  toFun p := ⟨p.proj, signedPointTwistTensorEquiv F E x s p.proj p.snd⟩
  invFun p := ⟨p.proj, (signedPointTwistTensorEquiv F E x s p.proj).symm p.snd⟩
  left_inv p := by simp only [LinearEquiv.symm_apply_apply]
  right_inv p := by simp only [LinearEquiv.apply_symm_apply]
  contMDiff_toFun := contMDiff_bundleMap_of_constant_coordinates
    (fun z ↦ signedPointTwistTensorEquiv F E x s z)
    (ProjectiveTensor.rid ℂ F).toLinearIsometry.toContinuousLinearMap
    fun _ _ hz w ↦ trivializationAt_signedPointTwistTensorEquiv hz.1 w
  contMDiff_invFun := contMDiff_bundleMap_of_constant_coordinates
    (fun z ↦ (signedPointTwistTensorEquiv F E x s z).symm)
    (ProjectiveTensor.rid ℂ F).symm.toLinearIsometry.toContinuousLinearMap fun _ z hz v ↦ by
      rw [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        LinearIsometryEquiv.eq_symm_apply]
      simpa only [LinearEquiv.apply_symm_apply] using
        (trivializationAt_signedPointTwistTensorEquiv hz.2
          ((signedPointTwistTensorEquiv F E x s z).symm v)).symm

/-- The total-space comparison fixes the base point and applies the fibrewise tensor map. -/
@[simp] theorem signedPointTwistTensorDiffeomorph_apply {n : ℕ∞ω}
    (p : TotalSpace PF TensorFibres) :
    signedPointTwistTensorDiffeomorph (n := n) F E x s p =
      ⟨p.proj, signedPointTwistTensorEquiv F E x s p.proj p.snd⟩ :=
  (rfl)

/-- The inverse comparison fixes the base point and applies the inverse fibrewise tensor map. -/
@[simp] theorem signedPointTwistTensorDiffeomorph_symm_apply {n : ℕ∞ω}
    (p : TotalSpace F (Twist x s).Fiber) :
    (signedPointTwistTensorDiffeomorph (n := n) F E x s).symm p =
      ⟨p.proj, (signedPointTwistTensorEquiv F E x s p.proj).symm p.snd⟩ :=
  (rfl)

end Smooth

/-! ### Twisting a tensor factor -/

section TensorFactor

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F']
  {L : X → Type*} [TopologicalSpace (TotalSpace F' L)] [∀ z, TopologicalSpace (L z)]
  [FiberBundle F' L] [∀ z, AddCommGroup (L z)] [∀ z, Module ℂ (L z)] [VectorBundle ℂ F' L]
  [FiniteDimensional ℂ F] [FiniteDimensional ℂ F']
  [∀ z, TopologicalSpace (E z ⊗[ℂ] L z)] [∀ z, IsModuleTopology ℂ (E z ⊗[ℂ] L z)]

local notation "PT" => ProjectiveTensor ℂ F F'
local notation "EL" => (fun z : X ↦ E z ⊗[ℂ] L z)

variable (F E F' L) in
/-- **Twisting a tensor product is twisting its second factor.** The fibre at `z` of the comparison
`(E ⊗ L)(±x) ≅ E ⊗ L(±x)`. A vector of the left side is a coordinate of `E z ⊗ L z` in the
preferred chart at `z`; the comparison replaces the factor in `L z` by its coordinate in the
preferred chart of `L` at `z`, which is a vector of `L(±x)`. -/
def tensorSignedPointTwistEquiv (x : X) (s : Bool) (z : X) :
    (signedPointTwistCore PT EL x s).Fiber z ≃ₗ[ℂ]
      E z ⊗[ℂ] (signedPointTwistCore F' L x s).Fiber z :=
  ((trivializationAt PT EL z).linearEquivAt ℂ z (mem_baseSet_trivializationAt _ _ z)).symm.trans
    (TensorProduct.congr (LinearEquiv.refl ℂ (E z))
      ((trivializationAt F' L z).linearEquivAt ℂ z (mem_baseSet_trivializationAt F' L z)))

/-- The comparison `(E ⊗ L)(±x) ≅ E ⊗ L(±x)` on the coordinate of a pure tensor. -/
theorem tensorSignedPointTwistEquiv_tmul (x : X) (s : Bool) (z : X) (v : E z) (l : L z) :
    tensorSignedPointTwistEquiv F E F' L x s z (trivializationAt PT EL z ⟨z, v ⊗ₜ[ℂ] l⟩).2 =
      TensorProduct.tmul (N := (signedPointTwistCore F' L x s).Fiber z) ℂ v
        (trivializationAt F' L z ⟨z, l⟩).2 :=
  -- the preferred chart of `E ⊗ L` at `z` and its inverse cancel
  congrArg _ (LinearEquiv.symm_apply_apply ((trivializationAt PT EL z).linearEquivAt ℂ z
    (mem_baseSet_trivializationAt _ _ z)) (v ⊗ₜ[ℂ] l))

variable {x : X} {s : Bool}
  [∀ z, TopologicalSpace (E z ⊗[ℂ] (signedPointTwistCore F' L x s).Fiber z)]
  [∀ z, IsModuleTopology ℂ (E z ⊗[ℂ] (signedPointTwistCore F' L x s).Fiber z)]

local notation "ELx" =>
  (fun z : X ↦ E z ⊗[ℂ] VectorBundleCore.Fiber (signedPointTwistCore F' L x s) z)

/-- In the preferred charts at any point, the comparison `(E ⊗ L)(±x) ≅ E ⊗ L(±x)` is the
identity. -/
theorem trivializationAt_tensorSignedPointTwistEquiv {a z : X}
    (hz : z ∈ (trivializationAt PT ELx a).baseSet) (w : (signedPointTwistCore PT EL x s).Fiber z) :
    (trivializationAt PT ELx a ⟨z, tensorSignedPointTwistEquiv F E F' L x s z w⟩).2 =
      (trivializationAt PT (signedPointTwistCore PT EL x s).Fiber a ⟨z, w⟩).2 := by
  classical
  rw [tensorProduct_trivializationAt_baseSet] at hz
  have hL : z ∈ (trivializationAt F' L a).baseSet := by
    simpa using (mem_signedPointTwistCore_baseSet.1
      (mem_signedPointTwistCore_trivializationAt_baseSet.1 hz.2)).1
  let e := (trivializationAt PT EL z).linearEquivAt ℂ z
    (mem_baseSet_trivializationAt _ _ z)
  obtain ⟨t, rfl⟩ := e.surjective w
  have key := signedPointTwistCore_trivializationAt_smul (F := PT)
    (E := EL) (x := x) (s := s) (a := a) (z := z) (by
      rw [tensorProduct_trivializationAt_baseSet]; exact ⟨hz.1, hL⟩) t 1
  rw [one_smul, mul_one] at key
  refine Eq.trans ?_ key.symm
  simp only [tensorProduct_trivializationAt_apply]
  refine LinearMap.congr_fun
    (f := TensorProduct.inCoordinates F E F' (signedPointTwistCore F' L x s).Fiber a z a z ∘ₗ
      (tensorSignedPointTwistEquiv F E F' L x s z).toLinearMap ∘ₗ e.toLinearMap)
    (g := signedPointTwistFactor x s (decide (z = x)) (decide (a = x)) z •
      TensorProduct.inCoordinates F E F' L a z a z) (TensorProduct.ext' fun v l ↦ ?_) t
  have hl := signedPointTwistCore_trivializationAt_smul (F := F') (E := L) (x := x) (s := s) hL l 1
  rw [one_smul, mul_one] at hl
  refine (congrArg _ (tensorSignedPointTwistEquiv_tmul x s z v l)).trans
    ((TensorProduct.inCoordinates_tmul_of_mem hz.1 hz.2 v _).trans ?_)
  rw [LinearMap.smul_apply, ← map_smul, ← TensorProduct.tmul_smul,
    TensorProduct.inCoordinates_tmul, map_smul, Trivialization.linearMapAt_apply, ite_eq_left hz.1,
    Trivialization.linearMapAt_apply, ite_eq_left hL]
  exact congrArg (fun u : F' ↦
    (⟨(trivializationAt F E a ⟨z, v⟩).2 ⊗ₜ[ℂ] u⟩ : PT)) hl

variable (F E F' L x s) in
/-- The comparison `(E ⊗ L)(±x) ≅ E ⊗ L(±x)` is `C^n` on total spaces, for every `n`. -/
theorem contMDiff_tensorSignedPointTwistEquiv {n : ℕ∞ω} :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ, PT)) (𝓘(ℂ).prod 𝓘(ℂ, PT)) n
      fun p : TotalSpace PT (signedPointTwistCore PT EL x s).Fiber ↦
        TotalSpace.mk' PT (E := ELx) p.proj
          (tensorSignedPointTwistEquiv F E F' L x s p.proj p.snd) :=
  contMDiff_bundleMap_of_constant_coordinates
    (fun z ↦ tensorSignedPointTwistEquiv F E F' L x s z) (ContinuousLinearMap.id ℂ PT)
    fun _ _ hz w ↦ trivializationAt_tensorSignedPointTwistEquiv hz.2 w

end TensorFactor

end TauCeti
