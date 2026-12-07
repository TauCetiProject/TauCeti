/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import TauCeti.Geometry.Contact.StableHamiltonian
public import TauCeti.Geometry.Manifold.DifferentialForm.Flow
public import TauCeti.Geometry.Symplectic.Manifold.Flat
public import TauCeti.Geometry.Symplectic.SymplecticTransport
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# The characteristic flow of a stable Hamiltonian structure

Let `(α, ω)` be a stable Hamiltonian structure on a finite-dimensional boundaryless manifold `M`
(`TauCeti.SmoothForm.IsStableHamiltonian`), with characteristic vector field `R`
(`TauCeti.SmoothForm.characteristicVectorField`), the vector field with `α(R) = 1`, `ι_R ω = 0`,
which also satisfies `ι_R dα = 0`. These are the end data of the cylindrical compactness theorem
of Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, and the closed orbits of `R` are the asymptotic
limits of the holomorphic curves it counts. This file constructs the flow of `R` and the linear
algebra of its closed orbits, generalizing the Reeb flow of a contact form, which is the case
`ω = dα`, to the closed-`α` (Levi-flat) case and to every other stable Hamiltonian structure.

* **Smoothness.** The characteristic vector field is smooth
  (`TauCeti.SmoothForm.IsStableHamiltonian.contMDiff_characteristicVectorField`). At each point
  where `α_x` is contact for `ω_x`, the map `v ↦ ι_v ω + α(v) α` from `T_x M` to `T_x^* M` is
  invertible, and `R(x)` is the preimage of `α_x`; since these maps form a smooth section of
  `Hom(TM, Hom(TM, ℝ))`, so do their inverses, and `R` is smooth near every such point
  (`TauCeti.SmoothForm.contMDiffAt_characteristicVectorField`). This is the argument for the
  Reeb vector field in `TauCeti.Geometry.Contact.Flat`, with `dα` replaced by `ω`.
* **Invariance.** Wherever the local flow `φ` of `R` (`TauCeti.flowOf`) is defined, it preserves
  both forms: `φₜ^* α = α` because `α(R) = 1` and `ι_R dα = 0`, and `φₜ^* ω = ω` because `ω` is
  closed and `ι_R ω = 0` (`IsStableHamiltonian.mpullback_flowOf_characteristicVectorField_apply`,
  `IsStableHamiltonian.mpullback_flowOf_characteristicVectorField_apply_twoForm`). So its
  differential preserves the hyperplane field `ξ = ker α`
  (`IsStableHamiltonian.mfderiv_flowOf_characteristicVectorField_mem_kerDistribution_iff`).
* **Symplectic transport.** The form `ω` is nondegenerate on each hyperplane `ξ_x`, a linear
  symplectic form on it (`IsStableHamiltonian.kerSymplecticForm`). Wherever the flow takes `p`
  to `q`, its differential restricts to a linear symplectomorphism `(ξ_p, ω_p) ≃ (ξ_q, ω_q)`
  (`IsStableHamiltonian.kerFlowEquiv`,
  `IsStableHamiltonian.isSymplectomorphism_kerFlowEquiv`).
* **Linearized return maps.** At a point `p` returning to itself at time `T`, the restriction of
  `dφ_T(p)` to `ξ_p` is the linearized return map (`IsStableHamiltonian.linearizedReturn`), a
  linear symplectomorphism of `(ξ_p, ω_p)`
  (`IsStableHamiltonian.isSymplectomorphism_linearizedReturnEquiv`). Its iterates are the
  return maps at the multiples of `T` (`IsStableHamiltonian.linearizedReturn_natCast_mul`), and
  flowing along the orbit conjugates it to the return map at the new base point
  (`IsStableHamiltonian.conj_kerFlowEquiv_linearizedReturn`), so its characteristic polynomial is
  an invariant of the orbit. Since `dφ_T(p)` fixes `R(p)` and preserves `ξ_p`, the characteristic
  polynomial of the full monodromy `dφ_T(p)` is `(X - 1)` times that of the linearized return map
  (`IsStableHamiltonian.charpoly_mfderiv_flowOf_characteristicVectorField`). So whether `1` is an
  eigenvalue of the linearized return map, the nondegeneracy condition that the compactness
  theorem imposes on closed orbits, depends only on the orbit and not on the base point.

For a contact form `α`, the characteristic vector field of `(α, dα)` is by definition the Reeb
vector field (`TauCeti.SmoothForm.characteristicVectorField_mextDerivₗ`), and the statements here
specialize to those of `TauCeti.Geometry.Contact.Flow` for the Reeb flow, whose proofs the ones
here follow.

## Main declarations

* `TauCeti.SmoothForm.contMDiffAt_characteristicVectorField`,
  `TauCeti.SmoothForm.IsStableHamiltonian.contMDiff_characteristicVectorField`: smoothness.
* `TauCeti.SmoothForm.IsStableHamiltonian.apply_mfderiv_flowOf_characteristicVectorField`,
  `TauCeti.SmoothForm.IsStableHamiltonian.apply_mfderiv_flowOf_characteristicVectorField_twoForm`:
  the differential of the local flow preserves `α` and `ω`.
* `TauCeti.SmoothForm.IsStableHamiltonian.kerSymplecticForm`: the linear symplectic form `ω_x` on
  `ξ_x`.
* `TauCeti.SmoothForm.IsStableHamiltonian.kerFlowLinearMap`,
  `TauCeti.SmoothForm.IsStableHamiltonian.kerFlowEquiv`: transport of `ξ` along the local flow.
* `TauCeti.SmoothForm.IsStableHamiltonian.linearizedReturn`,
  `TauCeti.SmoothForm.IsStableHamiltonian.linearizedReturnEquiv`: the linearized return map of a
  closed orbit.

## References

* F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki, E. Zehnder, *Compactness results in
  symplectic field theory*, Geom. Topol. 7 (2003), 799–888, arXiv:math/0308183, §2.1 and §2.3.
* K. Cieliebak, K. Mohnke, *Compactness for punctured holomorphic curves*, J. Symplectic Geom. 3
  (2005), 589–654, §2.
-/

public section

noncomputable section

open Bundle Function Manifold Module Polynomial Set Filter
open scoped Manifold Topology

namespace TauCeti.SmoothForm

/-! ### Smoothness of the characteristic vector field -/

section Smooth

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {α : SmoothForm I M ℝ 1} {ω : SmoothForm I M ℝ 2}

-- The map `v ↦ ι_v ω + α(v) α` at `x`, read in the model space `E` so that the bundle lemmas
-- apply to it.
omit [FiniteDimensional ℝ E] in
private theorem contMDiffAt_flat_add_smulRight (α : SmoothForm I M ℝ 1)
    (ω : SmoothForm I M ℝ 2) (x₀ : M) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) (⊤ : ℕ∞)
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        (SmoothTwoForm.flat ω x + (degreeOneEquiv α x).smulRight (degreeOneEquiv α x))) x₀ := by
  have hα₁ : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (⊤ : ℕ∞)
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x
        (degreeOneEquiv α x)) x₀ :=
    (contMDiffAt_sectionAlong_degreeOneEquiv_iff (b := id)).2 (α.contMDiff x₀)
  have hflat : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) (⊤ : ℕ∞)
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        (SmoothTwoForm.flat ω x)) x₀ := by
    simp_rw [SmoothTwoForm.flat_def]
    exact SmoothTwoForm.contMDiffAt_sectionAlong_flatL (b := id) (ω.contMDiff x₀)
  exact hflat.add_sectionAlong (hα₁.clm_bundle_smulRight hα₁)

omit [FiniteDimensional ℝ E] in
private theorem flat_add_smulRight_apply (x : M) (v w : TangentSpace I x) :
    (SmoothTwoForm.flat ω x + (degreeOneEquiv α x).smulRight (degreeOneEquiv α x)) v w =
      (ω.bilinFormAt x + (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ).smulRight
        (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ)) v w := by
  simp [SmoothTwoForm.flat_apply, bilinFormAt_apply]

private theorem isInvertible_flat_add_smulRight {x : M}
    (hc : Module.Dual.IsContact (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ)
      (ω.bilinFormAt x)) :
    (SmoothTwoForm.flat ω x + (degreeOneEquiv α x).smulRight (degreeOneEquiv α x)).IsInvertible :=
  ContinuousLinearMap.isInvertible_of_separatingLeft fun (v : TangentSpace I x) hv ↦
    hc.separatingLeft_add_smulRight (isAlt_bilinFormAt _ x) v fun w ↦
      (flat_add_smulRight_apply x v w).symm.trans (hv w)

private theorem characteristicVectorField_eq_inverse {x : M}
    (hc : Module.Dual.IsContact (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ)
      (ω.bilinFormAt x)) :
    α.characteristicVectorField ω x =
      (SmoothTwoForm.flat ω x + (degreeOneEquiv α x).smulRight (degreeOneEquiv α x)).inverse
        (degreeOneEquiv α x) := by
  -- The characteristic vector solves `ι_R ω + α(R) α = α`.
  have hR : (SmoothTwoForm.flat ω x + (degreeOneEquiv α x).smulRight (degreeOneEquiv α x))
      (α.characteristicVectorField ω x) = degreeOneEquiv α x := by
    have h := (hc.add_smulRight_apply_eq_self_iff (isAlt_bilinFormAt _ x)).2
      ⟨hc.apply_reebVector, LinearMap.ext fun w ↦
        hc.reebVector_mem_ker (isAlt_bilinFormAt _ x) ▸ rfl⟩
    refine ContinuousLinearMap.ext fun w ↦ ?_
    rw [flat_add_smulRight_apply, characteristicVectorField_def]
    exact LinearMap.congr_fun h w
  exact ((isInvertible_flat_add_smulRight hc).inverse_apply_self _).symm.trans (congrArg _ hR)

/-- **The characteristic vector field is smooth where `α` is contact for `ω`.** If `α_y` is
contact for `ω_y` at every point `y` near `x`, the characteristic vector field of `(α, ω)` is
smooth at `x`. -/
theorem contMDiffAt_characteristicVectorField {x : M}
    (hc : ∀ᶠ y in 𝓝 x, Module.Dual.IsContact (degreeOneEquiv α y : TangentSpace I y →ₗ[ℝ] ℝ)
      (ω.bilinFormAt y)) :
    ContMDiffAt I I.tangent (⊤ : ℕ∞)
      (fun y ↦ (⟨y, α.characteristicVectorField ω y⟩ : TangentBundle I M)) x := by
  have h := ((contMDiffAt_flat_add_smulRight α ω x).clm_bundle_inverse
    (isInvertible_flat_add_smulRight hc.self_of_nhds)).clm_bundle_apply
      ((contMDiffAt_sectionAlong_degreeOneEquiv_iff (b := id)).2 (α.contMDiff x))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hc] with y hy
  rw [characteristicVectorField_eq_inverse hy]
  rfl

/-- **The characteristic vector field of a stable Hamiltonian structure is smooth.** -/
theorem IsStableHamiltonian.contMDiff_characteristicVectorField (h : α.IsStableHamiltonian ω) :
    ContMDiff I I.tangent (⊤ : ℕ∞)
      (fun x ↦ (⟨x, α.characteristicVectorField ω x⟩ : TangentBundle I M)) :=
  fun _ ↦ contMDiffAt_characteristicVectorField (Eventually.of_forall h.isContact)

end Smooth

/-! ### The symplectic form on the hyperplane field -/

section Ker

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {α : SmoothForm I M ℝ 1} {ω : SmoothForm I M ℝ 2}

/-- The linear symplectic form on the hyperplane `ξ_x = ker α_x` induced by `ω_x`, for a stable
Hamiltonian structure `(α, ω)`: `(v, w) ↦ ω_x(v, w)`. -/
def IsStableHamiltonian.kerSymplecticForm (h : α.IsStableHamiltonian ω) (x : M) :
    SymplecticForm (α.kerDistribution x) :=
  let B : LinearMap.BilinForm ℝ (α.kerDistribution x) :=
    (ω.bilinFormAt x).domRestrict₁₂ (α.kerDistribution x) (α.kerDistribution x)
  have hAlt : B.IsAlt := fun v ↦ by
    rw [LinearMap.domRestrict₁₂_apply]
    exact (isAlt_bilinFormAt _ x).self_eq_zero v.val
  have hsep : B.SeparatingLeft := fun v hv ↦ Subtype.ext <|
    ((isStableHamiltonian_iff.1 h).2.1 x).2 v.val (mem_kerDistribution.1 v.property)
      fun w hw ↦ by
        have h := hv ⟨w, mem_kerDistribution.2 hw⟩
        rwa [LinearMap.domRestrict₁₂_apply, bilinFormAt_apply,
          SmoothBundleForm.eval₂_apply] at h
  { toBilinForm := B
    isAlt := hAlt
    nondegenerate := ⟨hsep, fun w hw ↦ hsep w fun v ↦ by
      rw [← hAlt.neg_eq v w, hw v, neg_zero]⟩ }

/-- Evaluating `kerSymplecticForm` on two vectors of `ker α_x` evaluates `ω_x` on them. -/
@[simp]
theorem IsStableHamiltonian.kerSymplecticForm_apply (h : α.IsStableHamiltonian ω) (x : M)
    (v w : α.kerDistribution x) :
    h.kerSymplecticForm x v w = ω.val x ![v.val, w.val] := by
  unfold IsStableHamiltonian.kerSymplecticForm
  dsimp only
  rw [LinearMap.domRestrict₁₂_apply, bilinFormAt_apply, SmoothBundleForm.eval₂_apply]

end Ker

/-! ### The local characteristic flow -/

section Flow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I (⊤ : ℕ∞) M]
  {α : SmoothForm I M ℝ 1} {ω : SmoothForm I M ℝ 2}

namespace IsStableHamiltonian

variable (h : α.IsStableHamiltonian ω)
include h

omit [I.Boundaryless] [T2Space M] in
/-- The characteristic vector field of a stable Hamiltonian structure is `C¹`. -/
private theorem contMDiff_one_characteristicVectorField :
    ContMDiff I I.tangent 1
      (fun x ↦ (⟨x, α.characteristicVectorField ω x⟩ : TangentBundle I M)) :=
  h.contMDiff_characteristicVectorField.of_le (by simp)

/-- **The local characteristic flow preserves `α`.** Wherever the flow of the characteristic
vector field through `x` is defined at time `t`, its time-`t` map pulls `α` back to itself at
`x`, since `α(R) = 1` and `ι_R dα = 0`. -/
theorem mpullback_flowOf_characteristicVectorField_apply {t : ℝ} {x : M}
    (hx : (t, x) ∈ flowDomain (α.characteristicVectorField ω)) :
    TauCeti.mpullback I I (flowOf (α.characteristicVectorField ω) t) α.val x = α.val x :=
  mpullback_flowOf_apply_of_interior_mextDeriv_eq_zero
    (contMDiff_one_characteristicVectorField h)
    (fun y ↦ apply_characteristicVectorField (h.isContact y))
    h.interior_mextDeriv_characteristicVectorField hx

/-- **The local characteristic flow preserves `ω`.** Wherever the flow of the characteristic
vector field through `x` is defined at time `t`, its time-`t` map pulls `ω` back to itself at
`x`, since `ω` is closed and `ι_R ω = 0`. -/
theorem mpullback_flowOf_characteristicVectorField_apply_twoForm {t : ℝ} {x : M}
    (hx : (t, x) ∈ flowDomain (α.characteristicVectorField ω)) :
    TauCeti.mpullback I I (flowOf (α.characteristicVectorField ω) t) ω.val x = ω.val x :=
  mpullback_flowOf_apply_of_mextDeriv_interior_eq_zero
    (contMDiff_one_characteristicVectorField h) h.isClosed
    (by rw [interior_characteristicVectorField h.isContact, mextDeriv_zero]) hx

/-- Wherever the local characteristic flow is defined, its differential preserves `α`
pointwise. -/
@[simp]
theorem apply_mfderiv_flowOf_characteristicVectorField {t : ℝ} {x : M}
    (hx : (t, x) ∈ flowDomain (α.characteristicVectorField ω)) (v : TangentSpace I x) :
    α.val (flowOf (α.characteristicVectorField ω) t x)
        ![mfderiv I I (flowOf (α.characteristicVectorField ω) t) x v] = α.val x ![v] := by
  have h := congrArg (fun β ↦ β ![v]) (h.mpullback_flowOf_characteristicVectorField_apply hx)
  simpa only [TauCeti.mpullback_apply, Matrix.cons_val_fin_one,
    ← Matrix.vec_single_eq_const] using h

/-- Wherever the local characteristic flow is defined, its differential preserves `ω`
pointwise. -/
@[simp]
theorem apply_mfderiv_flowOf_characteristicVectorField_twoForm {t : ℝ} {x : M}
    (hx : (t, x) ∈ flowDomain (α.characteristicVectorField ω)) (v w : TangentSpace I x) :
    ω.val (flowOf (α.characteristicVectorField ω) t x)
        ![mfderiv I I (flowOf (α.characteristicVectorField ω) t) x v,
          mfderiv I I (flowOf (α.characteristicVectorField ω) t) x w] = ω.val x ![v, w] :=
  (TauCeti.mpullback_apply_pair _ _ _ _ _).symm.trans
    (congrArg (· ![v, w]) (h.mpullback_flowOf_characteristicVectorField_apply_twoForm hx))

/-- The differential of the local characteristic flow preserves and reflects membership in
`ker α`. -/
theorem mfderiv_flowOf_characteristicVectorField_mem_kerDistribution_iff {t : ℝ} {x : M}
    (hx : (t, x) ∈ flowDomain (α.characteristicVectorField ω)) (v : TangentSpace I x) :
    mfderiv I I (flowOf (α.characteristicVectorField ω) t) x v ∈
        α.kerDistribution (flowOf (α.characteristicVectorField ω) t x) ↔
      v ∈ α.kerDistribution x := by
  rw [mem_kerDistribution, mem_kerDistribution, h.apply_mfderiv_flowOf_characteristicVectorField hx]

/-! ### Transport of the hyperplane field -/

/-- The differential of the local characteristic flow at `p`, restricted to the hyperplanes
`ξ_p → ξ_q` of `ker α`, when `flowOf (α.characteristicVectorField ω) t p = q`. -/
def kerFlowLinearMap {t : ℝ} {p q : M}
    (ht : (t, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hq : flowOf (α.characteristicVectorField ω) t p = q) :
    α.kerDistribution p →ₗ[ℝ] α.kerDistribution q := by
  subst hq
  exact (mfderiv I I (flowOf (α.characteristicVectorField ω) t) p).toLinearMap.restrict
    fun v hv ↦ (h.mfderiv_flowOf_characteristicVectorField_mem_kerDistribution_iff ht v).2 hv

/-- Evaluating `kerFlowLinearMap` is applying the differential of the local characteristic
flow. -/
@[simp]
theorem coe_kerFlowLinearMap_apply {t : ℝ} {p q : M}
    (ht : (t, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hq : flowOf (α.characteristicVectorField ω) t p = q) (v : α.kerDistribution p) :
    (h.kerFlowLinearMap ht hq v : TangentSpace I q) =
      mfderiv I I (flowOf (α.characteristicVectorField ω) t) p v := by
  subst hq
  rfl

/-- At time `0`, `kerFlowLinearMap` is the identity of `ξ_p`. -/
@[simp]
theorem kerFlowLinearMap_zero {p : M}
    (h0 : ((0 : ℝ), p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp : flowOf (α.characteristicVectorField ω) 0 p = p) :
    h.kerFlowLinearMap h0 hp = LinearMap.id := by
  refine LinearMap.ext fun v ↦ Subtype.ext ?_
  rw [h.coe_kerFlowLinearMap_apply, LinearMap.id_apply]
  exact mfderiv_flowOf_zero_apply_eq_self (α.characteristicVectorField ω) p v.val

/-- Composition law for `kerFlowLinearMap` along the local characteristic flow. -/
theorem kerFlowLinearMap_comp {s t : ℝ} {p q r : M}
    (hs : (s, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hq : flowOf (α.characteristicVectorField ω) s p = q)
    (ht : (t, q) ∈ flowDomain (α.characteristicVectorField ω))
    (hr : flowOf (α.characteristicVectorField ω) t q = r)
    (hst : (s + t, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hsr : flowOf (α.characteristicVectorField ω) (s + t) p = r) :
    (h.kerFlowLinearMap ht hr).comp (h.kerFlowLinearMap hs hq) = h.kerFlowLinearMap hst hsr := by
  refine LinearMap.ext fun v ↦ Subtype.ext ?_
  rw [LinearMap.comp_apply, h.coe_kerFlowLinearMap_apply, h.coe_kerFlowLinearMap_apply,
    h.coe_kerFlowLinearMap_apply]
  exact mfderiv_flowOf_add_apply (contMDiff_one_characteristicVectorField h) hs hq ht v.val

/-- The linear equivalence `ξ_p ≃ₗ[ℝ] ξ_q` induced by the differential of the local
characteristic flow when `flowOf (α.characteristicVectorField ω) t p = q`. Its inverse is
transport along time `-t`. -/
def kerFlowEquiv {t : ℝ} {p q : M} (ht : (t, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hq : flowOf (α.characteristicVectorField ω) t p = q) :
    α.kerDistribution p ≃ₗ[ℝ] α.kerDistribution q :=
  let hv := contMDiff_one_characteristicVectorField h
  have hneg : (-t, q) ∈ flowDomain (α.characteristicVectorField ω) :=
    hq ▸ neg_mem_flowDomain_flowOf hv ht
  have hback : flowOf (α.characteristicVectorField ω) (-t) q = p := hq ▸ flowOf_neg_flowOf hv ht
  LinearEquiv.ofLinearMap (h.kerFlowLinearMap ht hq) (h.kerFlowLinearMap hneg hback)
    (LinearMap.ext fun u ↦ Subtype.ext <| by
      rw [LinearMap.comp_apply, h.coe_kerFlowLinearMap_apply, h.coe_kerFlowLinearMap_apply,
        LinearMap.id_apply]
      subst hq
      exact mfderiv_flowOf_mfderiv_flowOf_neg_apply hv ht u.val)
    (LinearMap.ext fun v ↦ Subtype.ext <| by
      rw [LinearMap.comp_apply, h.coe_kerFlowLinearMap_apply, h.coe_kerFlowLinearMap_apply,
        LinearMap.id_apply]
      subst hq
      exact mfderiv_flowOf_neg_mfderiv_flowOf_apply hv ht v.val)

/-- The linear map underlying `kerFlowEquiv` is `kerFlowLinearMap`. -/
@[simp]
theorem toLinearMap_kerFlowEquiv {t : ℝ} {p q : M}
    (ht : (t, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hq : flowOf (α.characteristicVectorField ω) t p = q) :
    (h.kerFlowEquiv ht hq).toLinearMap = h.kerFlowLinearMap ht hq := by
  unfold kerFlowEquiv
  rfl

/-- Evaluating `kerFlowEquiv` is applying the differential of the local characteristic flow. -/
@[simp]
theorem coe_kerFlowEquiv_apply {t : ℝ} {p q : M}
    (ht : (t, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hq : flowOf (α.characteristicVectorField ω) t p = q) (v : α.kerDistribution p) :
    (h.kerFlowEquiv ht hq v : TangentSpace I q) =
      mfderiv I I (flowOf (α.characteristicVectorField ω) t) p v := by
  unfold kerFlowEquiv
  exact h.coe_kerFlowLinearMap_apply ht hq v

/-- The inverse of `kerFlowEquiv` is the differential of the local characteristic flow at time
`-t`. -/
@[simp]
theorem coe_kerFlowEquiv_symm_apply {t : ℝ} {p q : M}
    (ht : (t, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hq : flowOf (α.characteristicVectorField ω) t p = q) (u : α.kerDistribution q) :
    ((h.kerFlowEquiv ht hq).symm u : TangentSpace I p) =
      mfderiv I I (flowOf (α.characteristicVectorField ω) (-t)) q u := by
  let hv := contMDiff_one_characteristicVectorField h
  unfold kerFlowEquiv
  exact h.coe_kerFlowLinearMap_apply
    (hq ▸ neg_mem_flowDomain_flowOf hv ht) (hq ▸ flowOf_neg_flowOf hv ht) u

/-- **The local characteristic flow acts on `ξ = ker α` by linear symplectomorphisms of `ω`.** -/
theorem isSymplectomorphism_kerFlowEquiv {t : ℝ} {p q : M}
    (ht : (t, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hq : flowOf (α.characteristicVectorField ω) t p = q) :
    SymplecticForm.IsSymplectomorphism (h.kerSymplecticForm p) (h.kerSymplecticForm q)
      (h.kerFlowEquiv ht hq) := by
  subst hq
  rw [SymplecticForm.isSymplectomorphism_iff]
  intro v w
  simp only [kerSymplecticForm_apply, coe_kerFlowEquiv_apply,
    h.apply_mfderiv_flowOf_characteristicVectorField_twoForm ht]

/-! ### The linearized return map of a closed orbit -/

/-- **The linearized return map** at a point `p` returning to itself at time `T` under the
characteristic flow: the restriction of `d(flowOf (α.characteristicVectorField ω) T)_p` to
`ξ_p`. -/
def linearizedReturn {T : ℝ} {p : M} (hT : (T, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp : flowOf (α.characteristicVectorField ω) T p = p) :
    Module.End ℝ (α.kerDistribution p) :=
  h.kerFlowLinearMap hT hp

/-- The linearized return map packaged as a linear equivalence of `ξ_p`. -/
def linearizedReturnEquiv {T : ℝ} {p : M}
    (hT : (T, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp : flowOf (α.characteristicVectorField ω) T p = p) :
    α.kerDistribution p ≃ₗ[ℝ] α.kerDistribution p :=
  h.kerFlowEquiv hT hp

/-- The linear map underlying `linearizedReturnEquiv` is `linearizedReturn`. -/
@[simp]
theorem toLinearMap_linearizedReturnEquiv {T : ℝ} {p : M}
    (hT : (T, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp : flowOf (α.characteristicVectorField ω) T p = p) :
    (h.linearizedReturnEquiv hT hp).toLinearMap = h.linearizedReturn hT hp := by
  unfold linearizedReturnEquiv linearizedReturn
  exact h.toLinearMap_kerFlowEquiv hT hp

/-- Evaluating the linearized return map is applying the differential of the time-`T` map. -/
@[simp]
theorem coe_linearizedReturn_apply {T : ℝ} {p : M}
    (hT : (T, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp : flowOf (α.characteristicVectorField ω) T p = p) (v : α.kerDistribution p) :
    (h.linearizedReturn hT hp v : TangentSpace I p) =
      mfderiv I I (flowOf (α.characteristicVectorField ω) T) p v := by
  unfold linearizedReturn
  exact h.coe_kerFlowLinearMap_apply hT hp v

/-- Equal return times define the same linearized return map. -/
theorem linearizedReturn_congr_time {T₁ T₂ : ℝ} {p : M}
    (hT₁ : (T₁, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp₁ : flowOf (α.characteristicVectorField ω) T₁ p = p)
    (hT₂ : (T₂, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp₂ : flowOf (α.characteristicVectorField ω) T₂ p = p) (hT : T₁ = T₂) :
    h.linearizedReturn hT₁ hp₁ = h.linearizedReturn hT₂ hp₂ := by
  subst hT
  rfl

/-- At return time `0`, the linearized return map is `1`. -/
@[simp]
theorem linearizedReturn_zero {p : M}
    (h0 : ((0 : ℝ), p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp : flowOf (α.characteristicVectorField ω) 0 p = p) :
    h.linearizedReturn h0 hp = 1 :=
  h.kerFlowLinearMap_zero h0 hp

/-- **The linearized return map is a linear symplectomorphism of `(ξ_p, ω_p)`.** -/
theorem isSymplectomorphism_linearizedReturnEquiv {T : ℝ} {p : M}
    (hT : (T, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp : flowOf (α.characteristicVectorField ω) T p = p) :
    SymplecticForm.IsSymplectomorphism (h.kerSymplecticForm p) (h.kerSymplecticForm p)
      (h.linearizedReturnEquiv hT hp) :=
  h.isSymplectomorphism_kerFlowEquiv hT hp

/-- **Iterates of the linearized return map.** At an iterate return time `k * T`, the
linearized return map is the `k`-th power of the one at time `T`. -/
theorem linearizedReturn_natCast_mul {T : ℝ} {p : M}
    (hT : (T, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp : flowOf (α.characteristicVectorField ω) T p = p) (k : ℕ)
    (hkT : ((k : ℝ) * T, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hkp : flowOf (α.characteristicVectorField ω) ((k : ℝ) * T) p = p) :
    h.linearizedReturn hkT hkp = h.linearizedReturn hT hp ^ k := by
  have hv := contMDiff_one_characteristicVectorField h
  induction k with
  | zero =>
    simp_rw [Nat.cast_zero, zero_mul, pow_zero] at hkT hkp ⊢
    exact h.linearizedReturn_zero hkT hkp
  | succ k ih =>
    obtain ⟨hkT', hkp'⟩ := flowOf_natCast_mul_of_flowOf_eq hv hT hp k
    have hadd : T + (k : ℝ) * T = ((k + 1 : ℕ) : ℝ) * T := by push_cast; ring
    rw [pow_succ, ← ih hkT' hkp']
    refine LinearMap.ext fun v ↦ Subtype.ext ?_
    rw [mul_apply_eq_comp, h.coe_linearizedReturn_apply, h.coe_linearizedReturn_apply,
      h.coe_linearizedReturn_apply, ← hadd]
    exact (mfderiv_flowOf_add_apply hv hT hp hkT' v.val).symm

/-- **Base-point conjugacy along a closed orbit.** Flowing `p` to `q` at time `s` conjugates the
linearized return map at `p` to that at `q` by `kerFlowEquiv`. -/
theorem conj_kerFlowEquiv_linearizedReturn {s T : ℝ} {p q : M}
    (hs : (s, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hq : flowOf (α.characteristicVectorField ω) s p = q)
    (hT : (T, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp : flowOf (α.characteristicVectorField ω) T p = p)
    (hTq : (T, q) ∈ flowDomain (α.characteristicVectorField ω))
    (hq' : flowOf (α.characteristicVectorField ω) T q = q) :
    (h.kerFlowEquiv hs hq).conj (h.linearizedReturn hT hp) = h.linearizedReturn hTq hq' := by
  have hv := contMDiff_one_characteristicVectorField h
  have hintertwine : ∀ v : α.kerDistribution p,
      h.kerFlowEquiv hs hq (h.linearizedReturn hT hp v) =
        h.linearizedReturn hTq hq' (h.kerFlowEquiv hs hq v) := fun v ↦ Subtype.ext <| by
    rw [h.coe_kerFlowEquiv_apply, h.coe_linearizedReturn_apply, h.coe_linearizedReturn_apply,
      h.coe_kerFlowEquiv_apply, mfderiv_flowOf_add_apply hv hT hp hs v.val,
      mfderiv_flowOf_add_apply hv hs hq hTq v.val, add_comm]
  refine LinearMap.ext fun u ↦ ?_
  rw [LinearEquiv.conj_apply_apply, hintertwine, LinearEquiv.apply_symm_apply]

/-- The characteristic polynomial of the linearized return map is invariant along the orbit. -/
theorem charpoly_linearizedReturn_eq_of_flowOf {s T : ℝ} {p q : M}
    (hs : (s, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hq : flowOf (α.characteristicVectorField ω) s p = q)
    (hT : (T, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp : flowOf (α.characteristicVectorField ω) T p = p)
    (hTq : (T, q) ∈ flowDomain (α.characteristicVectorField ω))
    (hq' : flowOf (α.characteristicVectorField ω) T q = q) :
    (h.linearizedReturn hT hp).charpoly = (h.linearizedReturn hTq hq').charpoly := by
  rw [← h.conj_kerFlowEquiv_linearizedReturn hs hq hT hp hTq hq', LinearEquiv.charpoly_conj]

/-- **Monodromy splitting of a closed orbit.** Because `T_p M = ξ_p ⊕ ℝ R(p)` is preserved by
`dφ_T(p)`, with `dφ_T(p)(R(p)) = R(p)`, the characteristic polynomial of the full monodromy
`dφ_T(p)` is `(X - 1)` times that of the linearized return map on `ξ_p`. -/
theorem charpoly_mfderiv_flowOf_characteristicVectorField {T : ℝ} {p : M}
    (hT : (T, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp : flowOf (α.characteristicVectorField ω) T p = p) :
    (mfderiv I I (flowOf (α.characteristicVectorField ω) T) p).toLinearMap.charpoly =
      (X - 1) * (h.linearizedReturn hT hp).charpoly := by
  have hv := contMDiff_one_characteristicVectorField h
  let Mo : Module.End ℝ (TangentSpace I p) :=
    (mfderiv I I (flowOf (α.characteristicVectorField ω) T) p).toLinearMap
  have hfix : Mo (α.characteristicVectorField ω p) = α.characteristicVectorField ω p :=
    (mfderiv_flowOf_apply_self hv hT).trans (congrArg (α.characteristicVectorField ω) hp)
  set K := α.kerDistribution p
  set L := ℝ ∙ α.characteristicVectorField ω p
  have hMo : ∀ v : TangentSpace I p,
      Mo v = mfderiv I I (flowOf (α.characteristicVectorField ω) T) p v := fun v ↦
    congrFun (ContinuousLinearMap.coe_coe
      (mfderiv I I (flowOf (α.characteristicVectorField ω) T) p)) v
  have hK : K ≤ K.comap Mo := fun v hv' ↦ by
    rw [Submodule.mem_comap, hMo]
    have hm := (h.mfderiv_flowOf_characteristicVectorField_mem_kerDistribution_iff hT v).2 hv'
    rwa [hp] at hm
  have hres : Mo.restrict hK = h.linearizedReturn hT hp := by
    refine LinearMap.ext fun v ↦ Subtype.ext ?_
    rw [LinearMap.coe_restrict_apply, h.coe_linearizedReturn_apply, hMo]
  -- On the quotient `T_p M / ξ_p`, identified with the characteristic line, `dφ_T(p)` is `1`.
  let e := Submodule.quotientEquivOfIsCompl K L
    (isCompl_kerDistribution_span_characteristicVectorField (h.isContact p))
  have hQ : e.conj (K.mapQ K Mo hK) = 1 := by
    refine LinearMap.ext fun ⟨u, hu⟩ ↦ ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    simp only [e, LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
      comp_apply, Submodule.quotientEquivOfIsCompl_symm_apply, Submodule.mapQ_apply,
      Submodule.quotientEquivOfIsCompl_apply_mk, map_smul, hfix,
      Submodule.projectionOnto_apply_of_mem_left _ hu, one_apply_eq_self]
  have hcharQ : (K.mapQ K Mo hK).charpoly = X - 1 := by
    rw [← LinearEquiv.charpoly_conj e, hQ, LinearMap.charpoly_one,
      finrank_span_singleton (characteristicVectorField_ne_zero (h.isContact p)), pow_one]
  rw [LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ K Mo hK, hres, hcharQ, mul_comm]

end IsStableHamiltonian

end Flow

end TauCeti.SmoothForm
