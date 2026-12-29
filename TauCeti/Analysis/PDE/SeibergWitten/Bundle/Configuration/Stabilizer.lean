/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine.Circle

/-!
# Stabilizers of Seiberg–Witten configurations

Let `s` be a `Spinᶜ` structure of rank four over `B`. A gauge transformation `u : B → U(1)` sends a
configuration `(A, ψ)` to `(A - 2 u⁻¹ du, u ψ)`. Over a connected base it fixes `A` exactly when it
is constant. So the stabilizer of a reducible configuration, one with `ψ = 0`, is the group `U(1)`
of constant maps, and the stabilizer of an irreducible one is trivial.

## Main definitions

* `TauCeti.SpinCStructure.MonopoleConfiguration.stabilizerEquivCircle`: the stabilizer of a
  reducible configuration is `U(1)`.

## Main results

* `TauCeti.SpinCStructure.MonopoleConfiguration.mem_stabilizer_iff_of_spinor_eq_zero`: the
  stabilizer of a reducible configuration consists of the constant gauge transformations.
* `TauCeti.SpinCStructure.MonopoleConfiguration.stabilizer_eq_bot_of_spinor_ne_zero`: the gauge
  group acts freely on the irreducible configurations.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 6.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.SpinCStructure

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}

namespace MonopoleConfiguration

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {F : Type*} {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {s : SpinCStructure F E 4} [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  {c : s.MonopoleConfiguration o hQ b ρ hρ IB}

/-- A gauge transformation `u` fixes the connection of a configuration exactly when `u⁻¹ du = 0`. -/
theorem connection_smul_eq_iff {u : C^∞⟮IB, B; 𝓡 1, Circle⟯} :
    (u • c).connection = c.connection ↔ u.circleLogDeriv = 0 := by
  have h := (mpullback_proj_mapCoeff_realToCircleLieAlgebra_injective (IB := IB)
    (P := spinCDetCircleBundle 4 hpos s.P)).eq_iff (a := (-2 : ℝ) • u.circleLogDeriv) (b := 0)
  rw [map_zero, map_zero] at h
  rw [← Subtype.val_inj, coe_connection_smul, add_eq_left, h,
    smul_eq_zero_iff_right (by norm_num : (-2 : ℝ) ≠ 0)]

/-- **The stabilizer of a reducible configuration** over a connected base consists of the constant
gauge transformations. -/
theorem mem_stabilizer_iff_of_spinor_eq_zero [PreconnectedSpace B] (hc : c.spinor = 0)
    {u : C^∞⟮IB, B; 𝓡 1, Circle⟯} :
    u ∈ MulAction.stabilizer C^∞⟮IB, B; 𝓡 1, Circle⟯ c ↔ ∃ z, u = ContMDiffMap.const z := by
  rw [MulAction.mem_stabilizer_iff]
  have : u • c = c ↔ (u • c).connection = c.connection :=
    ⟨congrArg _, fun h ↦ MonopoleConfiguration.ext h
      (((spinor_smul_eq_zero_iff u c).2 hc).trans hc.symm)⟩
  rw [this, connection_smul_eq_iff, ContMDiffMap.circleLogDeriv_eq_zero_iff]
  exact exists_congr fun z ↦
    ⟨fun h ↦ ContMDiffMap.ext fun x ↦ (h x).trans (ContMDiffMap.const_apply z x).symm,
      fun h x ↦ by rw [h, ContMDiffMap.const_apply]⟩

/-- **The gauge group acts freely on the irreducible configurations** over a connected base. -/
theorem stabilizer_eq_bot_of_spinor_ne_zero [PreconnectedSpace B] (hc : c.spinor ≠ 0) :
    MulAction.stabilizer C^∞⟮IB, B; 𝓡 1, Circle⟯ c = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun u hu ↦ ?_
  rw [MulAction.mem_stabilizer_iff] at hu
  obtain ⟨z, hz⟩ := ContMDiffMap.circleLogDeriv_eq_zero_iff.1
    (connection_smul_eq_iff.1 (congrArg connection hu))
  obtain ⟨x, hx⟩ : ∃ x, c.spinor x ≠ 0 := by
    by_contra! h
    exact hc (ContMDiffSection.ext h)
  have h := spinor_smul_apply u c x
  rw [hu, hz] at h
  have hz₁ : z = 1 := Circle.ext <| smul_left_injective ℂ hx <| by
    beta_reduce
    rw [← h, Circle.coe_one, one_smul]
  exact ContMDiffMap.ext fun y ↦ by rw [hz, hz₁, ContMDiffMap.coe_one, Pi.one_apply]

/-- **The stabilizer of a reducible configuration over a connected base is `U(1)`**, acting by
constant gauge transformations. -/
def stabilizerEquivCircle [ConnectedSpace B] (hc : c.spinor = 0) :
    MulAction.stabilizer C^∞⟮IB, B; 𝓡 1, Circle⟯ c ≃* Circle :=
  let f : Circle →* MulAction.stabilizer C^∞⟮IB, B; 𝓡 1, Circle⟯ c :=
    { toFun z := ⟨ContMDiffMap.const z, (mem_stabilizer_iff_of_spinor_eq_zero hc).2 ⟨z, rfl⟩⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  (MulEquiv.ofBijective f <| by
    refine ⟨fun z w h ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
    · exact DFunLike.congr_fun (congrArg Subtype.val h) (Classical.arbitrary B)
    · obtain ⟨z, rfl⟩ := (mem_stabilizer_iff_of_spinor_eq_zero hc).1 hu
      exact ⟨z, rfl⟩).symm

/-- The inverse sends a point of the circle to the constant gauge transformation. -/
@[simp]
theorem coe_stabilizerEquivCircle_symm_apply [ConnectedSpace B] (hc : c.spinor = 0) (z : Circle) :
    ((stabilizerEquivCircle hc).symm z : C^∞⟮IB, B; 𝓡 1, Circle⟯) = ContMDiffMap.const z :=
  (rfl)

/-- The constant gauge transformation at the image of `u` is `u`. -/
@[simp]
theorem const_stabilizerEquivCircle_apply [ConnectedSpace B] (hc : c.spinor = 0)
    (u : MulAction.stabilizer C^∞⟮IB, B; 𝓡 1, Circle⟯ c) :
    (ContMDiffMap.const (stabilizerEquivCircle hc u) : C^∞⟮IB, B; 𝓡 1, Circle⟯) = u := by
  rw [← coe_stabilizerEquivCircle_symm_apply hc, MulEquiv.symm_apply_apply]

/-- The equivalence sends a gauge transformation in the stabilizer to its value at any point. -/
theorem stabilizerEquivCircle_apply [ConnectedSpace B] (hc : c.spinor = 0)
    (u : MulAction.stabilizer C^∞⟮IB, B; 𝓡 1, Circle⟯ c) (x : B) :
    stabilizerEquivCircle hc u = (u : C^∞⟮IB, B; 𝓡 1, Circle⟯) x :=
  (ContMDiffMap.const_apply _ x).symm.trans
    (DFunLike.congr_fun (const_stabilizerEquivCircle_apply hc u) x)

end MonopoleConfiguration

end TauCeti.SpinCStructure
