/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HomogeneousChart.Subgroup
public import TauCeti.Algebra.Lie.Current.Wakimoto.TriangularFrame
import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.UniversalPoint
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.RingTheory.Finiteness.Projective

/-!
# The Wakimoto homomorphism of a big cell

Let `G` be an affine group with Lie algebra `𝔤`, and let `𝔭` be a Lie subalgebra of `𝔤`. A chart of
the homogeneous space `P \ G` with values in the polynomials `O = R[x_i]`
(`LieSubalgebra.IsHomogeneousChart`) gives an action of `𝔤` by polynomial vector fields and its
correction in `O ⊗ 𝔭`. If the chart is the identity of `G` at the origin, then `𝔭` is the stabilizer
of the origin, and the correction of an element of `𝔭` is at the origin this element. If the
additive groups of `R` and of the space of states are torsion-free, then the results of
`TauCeti.Algebra.Lie.Current.Wakimoto.TriangularFrame` give affine currents of `𝔤` for a form `Φ` in
the tensor product of the beta-gamma system with every vertex algebra `B` with affine currents of
`𝔭` for the form `Φ - tr_{𝔤/𝔭}`, the restriction of `Φ` to `𝔭` shifted by the trace form of `𝔭` on
`𝔤 ⧸ 𝔭` (`LieSubalgebra.IsHomogeneousChart.isAffineCurrentMap_wakimotoCurrent`).

The hypothesis is that `𝔤` has a Lie subalgebra `𝔫` whose vector fields form a triangular frame,
without correction; it is then complementary to `𝔭`. If the chart is the inclusion of a closed
subgroup `N` with coordinate ring `R[x_i]`, then the vector fields of its Lie algebra `𝔫` are the
left-invariant ones. They form a frame, which is triangular as soon as it is so in the coordinates
`x_i` (`LieSubalgebra.IsHomogeneousChart.isTriangularFrame_of_subgroup`).

## Main results

* `LieSubalgebra.IsHomogeneousChart.isTriangularFrame_of_subgroup`: the Lie algebra of a subgroup
  with triangular left-invariant derivations is a triangular frame.
* `LieSubalgebra.IsHomogeneousChart.mem_iff_forall_constantCoeff_vectorField_eq_zero`: `𝔭` is the
  stabilizer of the origin.
* `LieSubalgebra.IsHomogeneousChart.isAffineCurrentMap_wakimotoCurrent`: the Wakimoto currents of a
  chart are affine currents.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge University Press (2007), §5.2
  for the action on the big cell, Theorem 6.1.6 for the Wakimoto homomorphism of a Borel subgroup,
  and §6.3 for its generalization to parabolic subgroups.
-/

public section

noncomputable section

open scoped TensorProduct
open MvPolynomial WithConv TauCeti TauCeti.Bialgebra TauCeti.CurrentAlgebra Derivation

namespace LieSubalgebra.IsHomogeneousChart

variable {ι R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {𝔫 𝔭 : LieSubalgebra R (Module.Dual R (Bialgebra.CotangentSpace R H))}

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R H)
local notation "O" => MvPolynomial ι R

section Subgroup

variable {K : Type*} [CommRing K] [HopfAlgebra R K] {φ : H →ₐc[R] K}

/-- **The Lie algebra of a subgroup is a triangular frame.** Let the chart be the inclusion `φ` of a
subgroup `N` with coordinate ring isomorphic to the polynomials, let `𝔫` be its Lie algebra, and let
the left-invariant derivations of `N` be strictly triangular in these coordinates. Then `𝔫` is a
triangular frame for the vector fields of the chart. -/
theorem isTriangularFrame_of_subgroup [Module.Projective R (Bialgebra.CotangentSpace R K)]
    (hg : 𝔭.IsHomogeneousChart (toConv (φ : H →ₐ[R] K)))
    (e : K ≃ₐ[R] O) (h𝔫 : 𝔫.toSubmodule = LinearMap.range (dualCotangentMap φ)) (w : ι → ℕ)
    (hw : ∀ (y : Module.Dual R (Bialgebra.CotangentSpace R K)) (i j : ι), w i ≤ w j →
      pderiv j (e (leftInvariantDerivation (cotangentLinearEquiv (B := R) y) (e.symm (X i)))) = 0) :
    IsTriangularFrame (hg.mapValue e).vectorField 𝔫 where
  bijective_liftBaseChange := by
    -- the tangent vectors of `N` are determined by their left-invariant derivations
    have hφ : Function.Injective (dualCotangentMap φ) := fun y y' hy ↦
      cotangentLinearEquiv.injective <| leftInvariantDerivation_injective <| by
        rw [← hg.vectorField_dualCotangentMap, hy, hg.vectorField_dualCotangentMap]
    have : Module.Finite R (Bialgebra.CotangentSpace R K) :=
      .of_projective_of_forall_comp_eq_zero (Bialgebra.cotangentSpaceMap φ) fun f hf ↦
        hφ (by rw [dualCotangentMap_eq_dualMap, LinearMap.dualMap_apply', hf, map_zero])
    let E : Module.Dual R (Bialgebra.CotangentSpace R K) ≃ₗ[R] 𝔫 :=
      (LinearEquiv.ofInjective _ hφ).trans (LinearEquiv.ofEq _ _ h𝔫.symm)
    have hE (y) : ((E y : 𝔫) : 𝔤) = dualCotangentMap φ y := by
      rw [LinearEquiv.trans_apply]
      exact LinearEquiv.ofInjective_apply (h := hφ) _ y
    let u := (leftInvariantDerivation.toLinearMap ∘ₗ
      (cotangentLinearEquiv (R := R) (A := K) (B := R)).toLinearMap).liftBaseChange K
    have hu : Function.Bijective u := liftBaseChange_leftInvariantDerivation_bijective
    let s := TensorProduct.congr e.toLinearEquiv E
    refine (Function.Bijective.of_comp_iff _ s.bijective).mp ?_
    convert (conjAlgEquiv_bijective e).comp hu using 1
    funext z
    induction z with
    | add z z' hz hz' =>
      simp only [Function.comp_apply, map_add] at hz hz' ⊢
      rw [hz, hz']
      ext; simp
    | tmul b y =>
      have hv : (hg.mapValue e).vectorField (E y) =
          (leftInvariantDerivation (cotangentLinearEquiv (B := R) y)).conjAlgEquiv e := by
        rw [hE, hg.vectorField_mapValue, hg.vectorField_dualCotangentMap]
      rw [Function.comp_apply, TensorProduct.congr_tmul, AlgEquiv.coe_toLinearEquiv,
        LinearMap.liftBaseChange_tmul]
      rw [LinearMap.comp_apply, Submodule.subtype_apply, LieHom.coe_toLinearMap, hv]
      ext c; simp [u]
  exists_weight := ⟨w, fun x hx i j hij ↦ by
    obtain ⟨y, rfl⟩ : x ∈ LinearMap.range (dualCotangentMap φ) := h𝔫 ▸ hx
    rw [hg.vectorField_mapValue, hg.vectorField_dualCotangentMap, conjAlgEquiv_apply]
    exact hw y i j hij⟩

end Subgroup

variable [Fintype ι] {W : Type*} [AddCommGroup W] [Module R W]
  {g : WithConv (H →ₐ[R] MvPolynomial ι R)} (hg : 𝔭.IsHomogeneousChart g)
  [HasUniqueDiv R] [HasUniqueDiv (MvPolynomial (ι × (ℕ ⊕ ℕ)) R ⊗[R] W)]
  {Φ : LinearMap.BilinForm R (Module.Dual R (Bialgebra.CotangentSpace R H))}
  {Ψ : LinearMap.BilinForm R 𝔭} {a b : R} {B : FormalVertexAxioms R W} {j : 𝔭 →ₗ[R] W}

omit [Fintype ι] [HasUniqueDiv R] in
/-- If a polynomial chart of `P \ G` is the identity of `G` at the origin, then `𝔭` is the
stabilizer of the origin: it consists of the elements whose vector fields vanish there. -/
theorem mem_iff_forall_constantCoeff_vectorField_eq_zero [Finite ι]
    (hg0 : AlgHom.mapValue (aeval (0 : ι → R)) g = 1) (x : 𝔤) :
    x ∈ 𝔭 ↔ ∀ i, constantCoeff (hg.vectorField x (X i)) = 0 := by
  refine ⟨fun hx i ↦ by simpa using hg.apply_vectorField_eq_zero_of_mem hg0 hx (X i), fun hx ↦ ?_⟩
  have := Fintype.ofFinite ι
  classical
  refine hg.mem_of_vectorField_mem_ker_smul_top hg0 ?_
  have h : hg.vectorField x = ∑ i, hg.vectorField x (X i) • pderiv i :=
    derivation_ext fun j ↦ by simp [← Derivation.coeFn_coe, pderiv_X, Pi.single_apply]
  rw [h]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul
    (RingHom.mem_ker.mpr (by simpa using hx i)) Submodule.mem_top

/-- **The Wakimoto currents of a chart.** Let `g` be a polynomial chart of `P \ G`, equal to the
identity at the origin, and let `𝔫` be a Lie subalgebra of `𝔤` which is a triangular frame without
correction. Let `Φ` be an invariant symmetric form on `𝔤` which vanishes on `𝔫`, and let `j` be
affine currents of `𝔭` in a vertex algebra `B` at the level of `Φ` shifted by the trace form of
`𝔤 ⧸ 𝔭`. Then the Wakimoto currents of the chart are affine currents of `𝔤` for `Φ`, if the additive
groups of `R` and of the space of states are torsion-free. -/
theorem isAffineCurrentMap_wakimotoCurrent (hF : IsTriangularFrame hg.vectorField 𝔫)
    (hg0 : AlgHom.mapValue (aeval (0 : ι → R)) g = 1)
    (hc𝔫 : ∀ x ∈ 𝔫, hg.correction x = 0) (hj : IsAffineCurrentMap Ψ b B j)
    (hΦ : (a • Φ).lieInvariant 𝔤) (hΦs : (a • Φ).IsSymm)
    (hΦ𝔫 : ∀ x ∈ 𝔫, ∀ y ∈ 𝔫, a * Φ x y = 0)
    (hlevel : ∀ x y : 𝔭,
      b * Ψ x y = a * Φ x y - LieModule.traceForm R 𝔭 (𝔤 ⧸ 𝔭.toLieSubmodule) x y) :
    IsAffineCurrentMap Φ a ((BetaGamma.formalVertexAxioms (ι := ι)).tensorProduct B)
      (hF.wakimotoCurrent B j hg.correction Φ a) := by
  refine hF.isAffineCurrentMap_wakimotoCurrent hj
    (hg.mem_iff_forall_constantCoeff_vectorField_eq_zero hg0) hΦ hΦs
    (fun x y z ↦ ?_) ⟨fun x y ↦ ?_⟩ hg.correction_lie hΦ𝔫 hc𝔫 fun x y ↦ ?_
  · have h1 := hΦ (x : 𝔤) y z
    have h2 := LieModule.traceForm_lieInvariant R 𝔭 (𝔤 ⧸ 𝔭.toLieSubmodule) x y z
    simp only [LinearMap.smul_apply, smul_eq_mul, hlevel, LieSubalgebra.coe_bracket] at h1 h2 ⊢
    rw [h1, h2]
    ring
  · simpa [hlevel, LieModule.traceForm_comm R 𝔭 _ x y] using hΦs.eq (x : 𝔤) y
  have h := Ψ.baseChange_rTensor_rTensor (aeval (0 : ι → R)) (hg.correction x) (hg.correction y)
  rw [hg.rTensor_correction_of_mem hg0 x.property, hg.rTensor_correction_of_mem hg0 y.property] at h
  have hΨ : constantCoeff (Ψ.baseChange O (hg.correction x) (hg.correction y)) = Ψ x y := by
    simpa using h.symm
  rw [hΨ, hlevel, add_sub_cancel]

end LieSubalgebra.IsHomogeneousChart
