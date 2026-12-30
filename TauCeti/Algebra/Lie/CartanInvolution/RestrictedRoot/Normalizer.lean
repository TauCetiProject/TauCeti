/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.WeylGroup
import Mathlib.Algebra.Lie.Derivation.Killing
import TauCeti.Algebra.Lie.EigenbasisScale
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Equiv
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Regular
import TauCeti.Analysis.InnerProductSpace.Projection.FixedPoint
import TauCeti.Analysis.InnerProductSpace.Spectral.Relative
import TauCeti.Analysis.Matrix.Exponential.EuclideanCLM
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.IdentityComponent
import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.RegularCentralizer
import TauCeti.LinearAlgebra.BilinearForm.OrthonormalBasis
import TauCeti.LinearAlgebra.Eigenspace.Split

/-!
# The normalizer of `𝔞` in `K_θ` acts by the Weyl group of the restricted roots

Let `θ` be a Cartan involution of a real Lie algebra `𝔤₀`, `K_θ` the inner automorphisms commuting
with `θ` (`LieEquiv.adjointFixedSubgroup`), and `𝔞` a maximal abelian subspace of the
`-1`-eigenspace `𝔭` of `θ`. `TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.WeylGroup` shows
that every element of the Weyl group `W(Σ)` of the restricted roots is the restriction to `𝔞` of
some `k ∈ K_θ`. This file proves the converse, so the image of `N_{K_θ}(𝔞)` in `GL(𝔞)` is exactly
`W(Σ)`.

## Main results

* `LieEquiv.IsCartanInvolution.apply_eq_self_of_mem_adjointFixedSubgroup`: an element of `K_θ`
  fixing an element `H₀ ∈ 𝔞 ⊆ 𝔭` whose centralizer centralizes `𝔞` fixes `𝔞` pointwise.
* `LieEquiv.IsCartanInvolution.apply_eq_self_of_mem_adjointFixedSubgroup_of_forall_ne_zero`: the
  same for `𝔞` maximal abelian and `H₀` on which no restricted root vanishes.
* `LieEquiv.IsCartanInvolution.mem_closure_of_mem_adjointFixedSubgroup`: the restriction to `𝔞` of
  an element of `K_θ` lies in `W(Σ)`.
* `LieEquiv.IsCartanInvolution.exists_mem_adjointFixedSubgroup_apply_eq_iff_mem_closure`: a linear
  automorphism of `𝔞` is the restriction of an element of `K_θ` if and only if it lies in `W(Σ)`.

## Proof outline

In a basis orthonormal for `B_θ`, the matrices of the elements of `Int(𝔤₀)` form a group `G` of
invertible matrices stable under transposition, whose Lie algebra consists of the matrices of the
`ad X`, and `K_θ` lands in the orthogonal part of `G`. Every symmetric `x` with `exp x ∈ G` lies on
a one-parameter group in `G`, because the logarithm of an automorphism diagonalized in an eigenbasis
is a derivation and derivations are inner. So the orthogonal part of `G` lies in the identity
component of `G` (`Subgroup.ambientConnectedComponentOfOne_inf_unitarySubgroup`), and an element of
it commuting with a regular element of the symmetric subspace `ad 𝔞` commutes with all of `ad 𝔞`
(`Subgroup.IsRegularElement.commute_of_mem_ambientConnectedComponentOfOne`). This is the first
result.

For the second, given `k ∈ K_θ` acting on `𝔞` by `w`, the simple transitivity of `W(Σ)` on the
chambers gives `c ∈ W(Σ)`, realized by some `k₁ ∈ K_θ`, with `c w` preserving the chamber of a
regular `H₀`. Then `c w` fixes a point of that chamber (averaging over the finite group it
generates), so `k₁ k` fixes a regular element, hence all of `𝔞`, and `w = c⁻¹ ∈ W(Σ)`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, Proposition 6.52 and
  Theorem 6.57.
* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Chapter VII, §2.
-/

public section

noncomputable section

open LieAlgebra Module Matrix

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

namespace LieEquiv.IsCartanInvolution

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L}

/-! ### Matrices in a `B_θ`-orthonormal basis -/

section Matrix

variable {n : Type*} [DecidableEq n] {b : Basis n ℝ L}

/-- The automorphisms of `L` as invertible matrices in the basis `b`. -/
private def toGL (b : Basis n ℝ L) [Fintype n] : (L ≃ₗ⁅ℝ⁆ L) →* GL n ℝ :=
  (Units.map (LinearMap.toMatrixAlgEquiv b).toMonoidHom).comp
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ L).symm.toMonoidHom.comp
      LieEquiv.toLinearEquivMonoidHom)

private theorem coe_toGL [Fintype n] (φ : L ≃ₗ⁅ℝ⁆ L) :
    (toGL b φ : Matrix n n ℝ) = LinearMap.toMatrix b b φ := by
  simp [toGL]
  -- The remaining goal only unfolds `LieEquiv.toLinearEquivMonoidHom` on `φ`.
  rfl

private theorem toGL_normedExp [Fintype n] [FiniteDimensional ℝ L] (D : LieDerivation ℝ L L) :
    toGL b D.normedExp = TauCeti.expUnit (LinearMap.toMatrix b b D) :=
  Units.ext <| by rw [coe_toGL, TauCeti.expUnit_coe, LieDerivation.toMatrix_normedExp]

/-- **One-parameter groups of automorphisms come from derivations**, in matrix form: if every
`exp (t Z)` is the matrix of an automorphism of `L`, then `Z` is the matrix of a derivation. -/
private theorem exists_lieDerivation_toMatrix_eq [Fintype n] [FiniteDimensional ℝ L]
    {Z : Matrix n n ℝ}
    (hZ : ∀ t : ℝ, ∃ g : L ≃ₗ⁅ℝ⁆ L, NormedSpace.exp (t • Z) = LinearMap.toMatrix b b g) :
    ∃ D : LieDerivation ℝ L L, LinearMap.toMatrix b b D = Z := by
  let e : L ≃ₗ[ℝ] EuclideanSpace ℝ n := b.equivFun.trans (WithLp.linearEquiv 2 ℝ (n → ℝ)).symm
  have he (x : L) : e x = WithLp.toLp 2 (b.equivFun x) := rfl
  have hmul (f : Module.End ℝ L) (x : L) :
      LinearMap.toMatrix b b f *ᵥ b.equivFun x = b.equivFun (f x) := by
    simpa using LinearMap.toMatrix_mulVec_repr b b f x
  obtain ⟨D, hD⟩ := (e.exists_lieDerivation_iff_forall_exp_smul
    (A := toEuclideanCLM (n := n) (𝕜 := ℝ) Z)).mpr fun t ↦ by
      obtain ⟨g, hg⟩ := hZ t
      refine ⟨g, fun x ↦ ?_⟩
      rw [← map_smul, ← toEuclideanCLM_exp, hg, he, he, toEuclideanCLM_toLp, hmul]
      simp
  refine ⟨D, ext_iff_mulVec.2 fun v ↦ ?_⟩
  obtain ⟨x, rfl⟩ := b.equivFun.surjective v
  have h := congr_arg WithLp.ofLp (hD x)
  rw [he, he, ofLp_toEuclideanCLM] at h
  rw [hmul]
  simpa using h.symm

/-- In matrix form, `f` commutes with `ad Y` exactly when it commutes with bracketing by `Y`. -/
private theorem commute_toMatrix_ad_iff [Fintype n] {f : Module.End ℝ L} {Y : L} :
    Commute (LinearMap.toMatrix b b f) (LinearMap.toMatrix b b (ad ℝ L Y)) ↔
      ∀ x, f ⁅Y, x⁆ = ⁅Y, f x⁆ := by
  rw [commute_iff_eq, ← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul,
    (LinearMap.toMatrix b b).injective.eq_iff, LinearMap.ext_iff]
  simp

end Matrix

variable [FiniteDimensional ℝ L]

omit [FiniteDimensional ℝ L] in
/-- The adjoint representation of a Lie algebra with a Cartan involution is injective. -/
private theorem injective_ad (hθ : θ.IsCartanInvolution) : Function.Injective (ad ℝ L) := by
  have := hθ.finiteDimensional
  have := hθ.isKilling
  refine fun x y h ↦ LieDerivation.injective_ad_of_center_eq_bot (R := ℝ) (L := L) (by simp) ?_
  ext z
  simpa using LinearMap.congr_fun h z

/-! ### The adjoint group as a self-adjoint group of matrices -/

section Realization

variable {n : Type*} [Fintype n] [DecidableEq n] {b : Basis n ℝ L}

/-- The matrices of the `e^{ad X}` have the matrices of the `ad (t X)` as one-parameter groups. -/
private theorem toMatrix_ad_mem_linearLieAlgebra (X : L) :
    LinearMap.toMatrix b b (ad ℝ L X) ∈ ((adjointGroup ℝ L).map (toGL b)).linearLieAlgebra :=
  Subgroup.mem_linearLieAlgebra_iff.2 fun t ↦ Subgroup.mem_map.2
    ⟨(LieDerivation.ad ℝ L (t • X)).normedExp, normedExp_ad_mem_adjointGroup _, by
      rw [toGL_normedExp, LieDerivation.coe_ad_apply_eq_ad_apply, map_smul, map_smul]⟩

/-- The matrix realization of `Int(𝔤₀)` lies in its own identity component. -/
private theorem map_toGL_adjointGroup_le :
    (adjointGroup ℝ L).map (toGL b) ≤
      ((adjointGroup ℝ L).map (toGL b)).ambientConnectedComponentOfOne := by
  conv_lhs => rw [adjointGroup_def, MonoidHom.map_closure]
  refine (Subgroup.closure_le _).2 ?_
  rintro _ ⟨_, ⟨X, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, toGL_normedExp, LieDerivation.coe_ad_apply_eq_ad_apply]
  exact Subgroup.expUnit_mem_ambientConnectedComponentOfOne (toMatrix_ad_mem_linearLieAlgebra X)

variable (hb : LinearMap.toMatrix₂ b b θ.twistedKillingForm = 1)
include hb

omit [FiniteDimensional ℝ L] in
/-- In a `B_θ`-orthonormal basis, transposition is the `B_θ`-adjoint `φ ↦ θ φ⁻¹ θ` on the matrices
of automorphisms. -/
private theorem star_toGL (φ : L ≃ₗ⁅ℝ⁆ L) : star (toGL b φ) = toGL b (θ.symm.conj φ.symm) := by
  refine Units.ext ?_
  rw [Units.coe_star, coe_toGL, coe_toGL, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial]
  exact (isAdjointPair_twistedKillingForm θ φ).transpose_toMatrix hb

/-- The matrix realization of `Int(𝔤₀)` is stable under transposition. -/
private theorem star_mem_map_toGL {g : GL n ℝ} (hg : g ∈ (adjointGroup ℝ L).map (toGL b)) :
    star g ∈ (adjointGroup ℝ L).map (toGL b) := by
  obtain ⟨φ, hφ, rfl⟩ := Subgroup.mem_map.1 hg
  rw [star_toGL hb]
  exact Subgroup.mem_map_of_mem _ ((LieEquiv.conj_mem_adjointGroup_iff _).2 (inv_mem hφ))

/-- **Symmetric matrices in the matrix realization of `Int(𝔤₀)` lie on one-parameter groups in
it.** If `exp x` is the matrix of an inner automorphism `φ` and `x` is symmetric, then `x` is the
matrix of a derivation: in an eigenbasis of `x`, `φ` scales each eigenvector by the exponential of
its eigenvalue, and taking logarithms gives a derivation. So `x` is the matrix of some `ad Z`, and
`exp (t x)` is the matrix of `e^{ad (t Z)}`. -/
private theorem expUnit_smul_mem_map_toGL (hθ : θ.IsCartanInvolution) {x : Matrix n n ℝ}
    (hx : IsSelfAdjoint x)
    (hgx : TauCeti.expUnit x ∈ (adjointGroup ℝ L).map (toGL b)) (t : ℝ) :
    TauCeti.expUnit (t • x) ∈ (adjointGroup ℝ L).map (toGL b) := by
  have := hθ.isKilling
  obtain ⟨φ, -, hφ⟩ := Subgroup.mem_map.1 hgx
  set X : Module.End ℝ L := Matrix.toLin b b x
  have hXx : LinearMap.toMatrix b b X = x := LinearMap.toMatrix_toLin b b x
  have hφx : LinearMap.toMatrix b b φ = NormedSpace.exp x := by
    rw [← coe_toGL, hφ, TauCeti.expUnit_coe]
  have hmul (f : Module.End ℝ L) (v : L) :
      LinearMap.toMatrix b b f *ᵥ b.equivFun v = b.equivFun (f v) := by
    simpa using LinearMap.toMatrix_mulVec_repr b b f v
  -- `X` is `B_θ`-self-adjoint, so it has an eigenbasis `c`.
  have hadj : θ.twistedKillingForm.IsSelfAdjoint X := by
    change LinearMap.IsAdjointPair _ _ X X
    rw [← Matrix.toLinearMap₂_toMatrix₂ b b θ.twistedKillingForm,
      hb, isAdjointPair_toLinearMap₂, Matrix.IsAdjointPair, ← conjTranspose_eq_transpose_of_trivial,
      ← star_eq_conjTranspose, hx.star_eq, Matrix.mul_one, Matrix.one_mul]
  obtain ⟨c, a, hc⟩ := Module.End.exists_basis_apply_eq_smul
    (hadj.iSup_eigenspace_eq_top hθ.posDef_twistedKillingForm)
  -- `φ` scales `c i` by `exp (a i)`.
  have hφc (i) : φ (c i) = algebraMap ℝ ℝ (Real.exp (a i)) • c i := by
    refine b.equivFun.injective ?_
    have hxc : x *ᵥ b.equivFun (c i) = a i • b.equivFun (c i) := by
      rw [← hXx, hmul, hc, map_smul]
    have h := exp_mulVec_of_mulVec_eq_smul hxc
    rw [← hφx, hmul] at h
    rw [Algebra.algebraMap_self, RingHom.id_apply, map_smul, Real.exp_eq_exp_ℝ]
    exact h
  -- The logarithm of `φ` in the eigenbasis is a derivation `D`, equal to `X`.
  let D := c.scaleLieDerivation (fun i ↦ Real.exp (a i)) hφc (fun x y ↦ φ.map_lie x y)
    (fun i ↦ (Real.exp_pos _).ne') Real.log fun s t hs ht ↦ Real.log_mul hs ht
  have hDX : (D : Module.End ℝ L) = X := c.ext fun i ↦ by
    simp [D, hc, Real.log_exp]
  obtain ⟨Z, hZ⟩ := LieDerivation.IsKilling.exists_eq_ad D
  refine Subgroup.mem_map.2 ⟨(LieDerivation.ad ℝ L (t • Z)).normedExp,
    normedExp_ad_mem_adjointGroup _, ?_⟩
  rw [toGL_normedExp, ← hXx, ← hDX, ← hZ]
  simp

/-- The matrix of an element of `K_θ` is orthogonal. -/
private theorem toGL_mem_unitarySubgroup {k : L ≃ₗ⁅ℝ⁆ L} (hk : k ∈ θ.adjointFixedSubgroup) :
    toGL b k ∈ unitarySubgroup (GL n ℝ) := by
  have hθk : θ.symm.conj k.symm = k⁻¹ := by
    have h := (mem_adjointFixedSubgroup.1 hk).2
    ext x
    simpa [conj_apply] using
      (congr_arg (fun ψ : L ≃ₗ⁅ℝ⁆ L ↦ θ.symm (ψ.symm (θ x))) h).symm
  have hs : star (toGL b k) = (toGL b k)⁻¹ := by rw [star_toGL hb, hθk, map_inv]
  rw [mem_unitarySubgroup_iff, Unitary.mem_iff, hs]
  exact ⟨inv_mul_cancel _, mul_inv_cancel _⟩

end Realization

/-! ### Elements of `K_θ` fixing a regular element -/

/-- **An element of `K_θ` fixing a regular element of `𝔞` fixes `𝔞`.** Let `θ` be a Cartan
involution of a real Lie algebra, `𝔞` a subspace of its `-1`-eigenspace `𝔭`, and `H₀ ∈ 𝔞` regular
in the sense that every element of `𝔤₀` commuting with `H₀` commutes with `𝔞`. An inner automorphism
`k ∈ K_θ` commuting with `θ` and fixing `H₀` fixes every element of `𝔞`.

That `k` is inner is needed. On `𝔰𝔩₃(ℝ)` with `θ X = -Xᵀ`, let `J` be the antidiagonal permutation
matrix. The outer automorphism `X ↦ -J Xᵀ J` commutes with `θ` and fixes the regular element
`diag(1, 0, -1)`, but it sends `diag(1, -1, 0)` to `diag(0, 1, -1)`. -/
theorem apply_eq_self_of_mem_adjointFixedSubgroup (hθ : θ.IsCartanInvolution)
    {𝔞 : Submodule ℝ L} (h𝔞 : 𝔞 ≤ θ.cartanP) {H₀ : L} (hH₀ : H₀ ∈ 𝔞)
    (hreg : ∀ Y : L, ⁅Y, H₀⁆ = 0 → ∀ H ∈ 𝔞, ⁅Y, H⁆ = 0) {k : L ≃ₗ⁅ℝ⁆ L}
    (hk : k ∈ θ.adjointFixedSubgroup) (hkH₀ : k H₀ = H₀) {H : L} (hH : H ∈ 𝔞) : k H = H := by
  have := hθ.isKilling
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_basis_toMatrix₂_eq_one
    hθ.isSymm_twistedKillingForm hθ.posDef_twistedKillingForm
  set G := (adjointGroup ℝ L).map (toGL b)
  set 𝔞m : Submodule ℝ (Matrix (Fin (finrank ℝ L)) (Fin (finrank ℝ L)) ℝ) :=
    𝔞.map ((LinearMap.toMatrix b b).toLinearMap ∘ₗ (ad ℝ L : L →ₗ[ℝ] Module.End ℝ L))
  have hs (A) (hA : A ∈ 𝔞m) : A.IsSymm := by
    obtain ⟨Y, hY, rfl⟩ := Submodule.mem_map.1 hA
    exact LinearMap.IsAdjointPair.transpose_toMatrix
      (ad_mem_selfAdjointSubmodule_twistedKillingForm (h𝔞 hY)) hb
  have hle (A) (hA : A ∈ 𝔞m) : A ∈ G.linearLieAlgebra := by
    obtain ⟨Y, -, rfl⟩ := Submodule.mem_map.1 hA
    exact toMatrix_ad_mem_linearLieAlgebra Y
  -- `ad H₀` is regular in `𝔞m` for `G`, since the Lie algebra of `G` consists of the `ad Y`.
  have hreg' : G.IsRegularElement 𝔞m (LinearMap.toMatrix b b (ad ℝ L H₀)) := by
    refine ⟨Submodule.mem_map_of_mem hH₀, fun Z hZ hZH A hA ↦ ?_⟩
    obtain ⟨D, hD⟩ := exists_lieDerivation_toMatrix_eq (b := b) (Z := Z) fun t ↦ by
      obtain ⟨g, -, hg⟩ := Subgroup.mem_map.1 (Subgroup.mem_linearLieAlgebra_iff.1 hZ t)
      exact ⟨g, by rw [← TauCeti.expUnit_coe, ← hg, coe_toGL]⟩
    obtain ⟨Y, rfl⟩ := LieDerivation.IsKilling.exists_eq_ad D
    obtain ⟨H, hH, rfl⟩ := Submodule.mem_map.1 hA
    rw [← hD, LieDerivation.coe_ad_apply_eq_ad_apply] at hZH ⊢
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    have hYH₀ : ⁅Y, H₀⁆ = 0 := injective_ad hθ <| LinearMap.ext fun x ↦ by
      rw [ad_apply, lie_lie, sub_eq_zero.2 (by simpa using commute_toMatrix_ad_iff.1 hZH x),
        map_zero, LinearMap.zero_apply]
    refine commute_toMatrix_ad_iff.2 fun x ↦ ?_
    have h := lie_lie Y H x
    rw [hreg Y hYH₀ H hH, zero_lie, eq_comm, sub_eq_zero] at h
    simpa using h
  -- `k` lies in the identity component of the orthogonal part of `G`.
  have hkK : toGL b k ∈ (G ⊓ unitarySubgroup (GL _ ℝ)).ambientConnectedComponentOfOne := by
    rw [← Subgroup.ambientConnectedComponentOfOne_inf_unitarySubgroup
      (fun g hg ↦ star_mem_map_toGL hb hg)
      (fun x hx hgx t ↦ expUnit_smul_mem_map_toGL hb hθ hx hgx t)]
    exact ⟨map_toGL_adjointGroup_le (Subgroup.mem_map_of_mem _ (adjointFixedSubgroup_le hk)),
      toGL_mem_unitarySubgroup hb hk⟩
  have hkc : Commute (toGL b k : Matrix _ _ ℝ) (LinearMap.toMatrix b b (ad ℝ L H₀)) := by
    rw [coe_toGL]
    exact commute_toMatrix_ad_iff.2 fun x ↦ by simpa [hkH₀] using k.map_lie H₀ x
  have h := hreg'.commute_of_mem_ambientConnectedComponentOfOne hs hle hkK hkc
    (Submodule.mem_map_of_mem hH)
  rw [coe_toGL, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h
  -- So `ad (k H) = ad H`.
  refine injective_ad hθ (LinearMap.ext fun x ↦ ?_)
  obtain ⟨y, rfl⟩ := k.surjective x
  simpa [← LieEquiv.map_lie] using commute_toMatrix_ad_iff.1 h y

/-- **An element of `K_θ` fixing a regular element of `𝔞` fixes `𝔞`**, for a maximal abelian `𝔞`
and an `H₀ ∈ 𝔞` on which no restricted root vanishes. -/
theorem apply_eq_self_of_mem_adjointFixedSubgroup_of_forall_ne_zero (hθ : θ.IsCartanInvolution)
    {𝔞 : Submodule ℝ L} (h𝔞 : θ.IsMaximalAbelianInP 𝔞) {H₀ : 𝔞}
    (hH₀ : ∀ μ ∈ 𝔞.restrictedRoots, μ H₀ ≠ 0) {k : L ≃ₗ⁅ℝ⁆ L}
    (hk : k ∈ θ.adjointFixedSubgroup) (hkH₀ : k H₀ = H₀) (H : 𝔞) : k H = H := by
  refine hθ.apply_eq_self_of_mem_adjointFixedSubgroup h𝔞.le_cartanP H₀.property
    (fun Y hY H' hH' ↦ ?_) hk hkH₀ H.property
  -- `Y` commutes with the regular `H₀`, so it lies in the centralizer `𝔤_0` of `𝔞`.
  have hY0 : Y ∈ 𝔞.restrictedRootSpace 0 := by
    rw [← hθ.isReductiveCartanInvolution.ker_ad_eq_restrictedRootSpace_zero h𝔞.le_cartanP
      (fun _ hx _ hy ↦ h𝔞.lie_eq_zero hx hy) hH₀, LinearMap.mem_ker, ad_apply, ← lie_skew, hY,
      neg_zero]
  rw [← lie_skew, Submodule.mem_restrictedRootSpace_zero.1 hY0 ⟨H', hH'⟩, neg_zero]

variable {𝔞 : Submodule ℝ L} {hθ : θ.IsCartanInvolution} {h𝔞 : θ.IsMaximalAbelianInP 𝔞}

omit [FiniteDimensional ℝ L] in
/-- An element `v` of the automorphism group of the restricted root pairing acts on `𝔞*` by the
transpose of its action on `𝔞`: `(v λ)(H) = λ(v^∨ H)`. -/
private theorem restrictedRootPairing_smul_apply (v : (hθ.restrictedRootPairing h𝔞).Aut)
    (μ : Dual ℝ 𝔞) (H : 𝔞) : (v • μ) H = μ (v.coweightEquiv H) := by
  have h := LinearMap.congr_fun (RootPairing.Hom.weight_coweight_transpose_apply
    (hθ.restrictedRootPairing h𝔞) (hθ.restrictedRootPairing h𝔞) H v.toHom) μ
  -- The action on `𝔞*` is by definition the weight map.
  have hs : v • μ = v.toHom.weightMap μ := rfl
  rw [hs]
  simpa using h

omit [FiniteDimensional ℝ L] in
/-- The coweight map of an element of the Weyl group lies in the group generated by the
coreflections. -/
private theorem coweightEquiv_mem_closure {v : (hθ.restrictedRootPairing h𝔞).Aut}
    (hv : v ∈ (hθ.restrictedRootPairing h𝔞).weylGroup) :
    v.coweightEquiv ∈
      Subgroup.closure (Set.range (hθ.restrictedRootPairing h𝔞).coreflection) := by
  induction hv using RootPairing.weylGroup.induction with
  | mem i =>
    rw [RootPairing.Equiv.reflection_coweightEquiv]
    exact Subgroup.subset_closure ⟨i, rfl⟩
  | one =>
    have h : (1 : (hθ.restrictedRootPairing h𝔞).Aut).coweightEquiv = 1 := by
      ext H
      simp
    rw [h]
    exact one_mem _
  | mul x y _ _ hx hy =>
    have h : (x * y).coweightEquiv = y.coweightEquiv * x.coweightEquiv := by
      ext H
      simp
    rw [h]
    exact mul_mem hy hx

variable (hθ h𝔞)

/-- **`N_{K_θ}(𝔞)` acts on `𝔞` by the Weyl group of the restricted roots.** Let `θ` be a Cartan
involution of a real Lie algebra and `𝔞` a maximal abelian subspace of its `-1`-eigenspace `𝔭`. If
`k ∈ K_θ` restricts to `w` on `𝔞`, then `w` lies in the group `W(Σ)` generated by the coreflections
of the restricted root pairing. -/
theorem mem_closure_of_mem_adjointFixedSubgroup {k : L ≃ₗ⁅ℝ⁆ L}
    (hk : k ∈ θ.adjointFixedSubgroup) {w : 𝔞 ≃ₗ[ℝ] 𝔞} (hkw : ∀ H : 𝔞, k H = w H) :
    w ∈ Subgroup.closure (Set.range (hθ.restrictedRootPairing h𝔞).coreflection) := by
  have hroot (e : L ≃ₗ⁅ℝ⁆ L) (f : 𝔞 ≃ₗ[ℝ] 𝔞) (hef : ∀ H : 𝔞, e H = f H) (μ : Dual ℝ 𝔞) :
      μ ∘ₗ f.toLinearMap ∈ 𝔞.restrictedRoots ↔ μ ∈ 𝔞.restrictedRoots :=
    Submodule.comp_mem_restrictedRoots_iff fun H ↦ (hef H).symm
  -- A regular `H₀`, and the element `v` of the Weyl group carrying the chamber of `w H₀` back to
  -- that of `H₀`; its action `c` on `𝔞` is the action of some `k₁ ∈ K_θ`.
  obtain ⟨H₀, hH₀⟩ := 𝔞.exists_forall_restrictedRoots_apply_ne_zero
  have hwH₀ : ∀ μ ∈ 𝔞.restrictedRoots, μ (w H₀) ≠ 0 := fun μ hμ ↦
    hH₀ _ ((hroot k w hkw μ).2 hμ)
  obtain ⟨⟨v, hv⟩, hvpos, -⟩ := hθ.existsUnique_weylGroup_forall_restrictedRoots_pos_iff h𝔞 hH₀ hwH₀
  set c := v.coweightEquiv
  have hc := coweightEquiv_mem_closure hv
  obtain ⟨k₁, hk₁, hk₁c⟩ := hθ.exists_mem_adjointFixedSubgroup_apply_eq_of_mem_closure h𝔞 hc
  -- `k₁ k ∈ K_θ` acts on `𝔞` by `c w`, which preserves the chamber of `H₀`.
  have hkk : ∀ H : 𝔞, (k₁ * k) H = (c * w) H := fun H ↦ by
    rw [mul_apply_eq_comp, hkw, hk₁c, mul_apply_eq_comp]
  have hpos {μ : Dual ℝ 𝔞} (hμ : μ ∈ 𝔞.restrictedRoots) (h0 : 0 < μ H₀) : 0 < μ ((c * w) H₀) := by
    rw [mul_apply_eq_comp, ← restrictedRootPairing_smul_apply]
    exact (hvpos μ hμ).2 h0
  -- `c w` fixes a point `H` of the chamber of `H₀`, a regular element.
  obtain ⟨H, hH, hHpos⟩ := LinearMap.BilinForm.exists_apply_eq_self_forall_pos
    (B := (killingForm ℝ L).restrict 𝔞) (S := {μ ∈ 𝔞.restrictedRoots | 0 < μ H₀})
    (g := ((c * w : 𝔞 ≃ₗ[ℝ] 𝔞) : 𝔞 →ₗ[ℝ] 𝔞)) (x₀ := H₀)
    (hθ.posDef_killingForm_restrict h𝔞.le_cartanP)
    ((hθ.finite_restrictedRoots 𝔞).subset (Set.sep_subset _ _))
    (fun H ↦ by
      simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
        LinearEquiv.coe_toLinearMap, ← hkk, killingForm_of_equiv_apply])
    (fun γ ⟨hγ, h0⟩ ↦ ⟨(hroot _ _ hkk γ).2 hγ, hpos hγ h0⟩) fun γ ⟨_, h0⟩ ↦ h0
  have hHreg : ∀ μ ∈ 𝔞.restrictedRoots, μ H ≠ 0 := fun μ hμ ↦ by
    rcases (hH₀ μ hμ).lt_or_gt with h | h
    · have h' := hHpos (-μ) ⟨(LieEquiv.neg_mem_restrictedRoots_iff h𝔞.le_cartanP).2 hμ,
        by simpa using h⟩
      simp only [LinearMap.neg_apply, neg_pos] at h'
      exact h'.ne
    · exact (hHpos μ ⟨hμ, h⟩).ne'
  -- So `k₁ k` fixes `𝔞`, and `w = c⁻¹`.
  have h1 : c * w = 1 := LinearEquiv.ext fun H' ↦ Subtype.ext <| by
    rw [← hkk]
    exact hθ.apply_eq_self_of_mem_adjointFixedSubgroup_of_forall_ne_zero h𝔞 hHreg
      (mul_mem hk₁ hk) (by rw [hkk]; exact congr_arg _ hH) H'
  rw [eq_inv_of_mul_eq_one_right h1]
  exact inv_mem hc

/-- **The restricted Weyl group of `K_θ` is the Weyl group of the restricted roots.** For a Cartan
involution `θ` of a real Lie algebra and a maximal abelian subspace `𝔞` of `𝔭`, a linear
automorphism `w` of `𝔞` is the restriction of some `k ∈ K_θ` exactly when it lies in the group
`W(Σ)` generated by the coreflections of the restricted root pairing. So
`N_{K_θ}(𝔞) / Z_{K_θ}(𝔞) ≅ W(Σ)`. -/
theorem exists_mem_adjointFixedSubgroup_apply_eq_iff_mem_closure {w : 𝔞 ≃ₗ[ℝ] 𝔞} :
    (∃ k ∈ θ.adjointFixedSubgroup, ∀ H : 𝔞, k H = w H) ↔
      w ∈ Subgroup.closure (Set.range (hθ.restrictedRootPairing h𝔞).coreflection) :=
  ⟨fun ⟨_, hk, hkw⟩ ↦ mem_closure_of_mem_adjointFixedSubgroup hθ h𝔞 hk hkw,
    hθ.exists_mem_adjointFixedSubgroup_apply_eq_of_mem_closure h𝔞⟩

end LieEquiv.IsCartanInvolution
