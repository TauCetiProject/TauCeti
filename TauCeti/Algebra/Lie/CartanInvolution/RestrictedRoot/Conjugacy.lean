/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Regular
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Calculus.LocalExtr.Exponential
import TauCeti.Analysis.InnerProductSpace.Operator.BilinearAutomorphism

/-!
# Conjugacy of maximal abelian subspaces of `𝔭`

Let `θ` be a Cartan involution of a real Lie algebra `𝔤₀`, with `-1`-eigenspace `𝔭` and fixed
subalgebra `𝔨`, and let `𝔞` be a maximal abelian subspace of `𝔭`. Every element `Y` of `𝔭` is
carried into `𝔞` by an automorphism of `𝔤₀` commuting with `θ`, so `𝔭` is the union of the images
of `𝔞` under such automorphisms. Consequently any two maximal abelian subspaces of `𝔭` are carried
onto each other by an automorphism commuting with `θ`, and they have the same dimension: for a
fixed Cartan involution, `finrank ℝ 𝔞` does not depend on the choice of `𝔞`. This is the
independence of the real rank from `𝔞`; its independence from `θ` is
`LieEquiv.IsMaximalAbelianInP.finrank_eq_realRank`, by the conjugacy of Cartan involutions
(`LieEquiv.IsCartanInvolution.exists_conj_normedExp_ad_eq`).

The proof is the nearest-point argument on a compact orbit. Make `𝔤₀` an inner product space with
the twisted Killing form `B_θ(x, y) = -B(x, θ y)`. Among the `B_θ`-unitary operators, those
preserving the bracket and commuting with `θ` form a compact set `S`
(`ContinuousLinearMap.isCompact_setOf_mem_unitary_map_apply_apply_commute`), and `S` is stable
under left multiplication by `exp (ad X)` for `X ∈ 𝔨`, because `ad X` is a `B_θ`-skew derivation
commuting with `θ` (`ContinuousLinearMap.exp_mul_mem_setOf_mem_unitary_map_apply_apply_commute`).
For `H ∈ 𝔭`, a maximizer `u ∈ S` of `B_θ(H, u Y)` is critical along these one-parameter groups
(`IsMaxOn.hasFDerivAt_apply_mul_eq_zero`): `B([X, u Y], H) = 0` for every `X ∈ 𝔨`. So `u Y`
commutes with `H` (`LieEquiv.IsCartanInvolution.lie_eq_zero_of_forall_killingForm_lie_eq_zero`:
taking `X = [u Y, H] ∈ 𝔨` gives `B(X, X) = 0`, and the Killing form is negative definite on `𝔨`).
For `H` regular in `𝔞`, whose centralizer in `𝔭` is `𝔞`, this puts `u Y` in `𝔞`.

The automorphisms obtained this way commute with `θ`; this file does not show that they lie in
the identity component `K_θ` of that group inside the inner automorphism group `Int(𝔤₀)`.

## Main results

* `LieEquiv.IsCartanInvolution.exists_lieEquiv_lie_eq_zero`: for `Y, H ∈ 𝔭`, some automorphism
  `k` commuting with `θ` makes `k Y` commute with `H`.
* `LieEquiv.IsMaximalAbelianInP.exists_lieEquiv_apply_mem`: every element of `𝔭` is carried into
  a maximal abelian subspace `𝔞` by an automorphism commuting with `θ`.
* `LieEquiv.IsMaximalAbelianInP.exists_lieEquiv_map_eq`: two maximal abelian subspaces of `𝔭`
  are carried onto each other by an automorphism commuting with `θ`.
* `LieEquiv.IsMaximalAbelianInP.finrank_eq`: two maximal abelian subspaces of `𝔭` have the same
  dimension.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, Theorem 6.51, whose proof
  is the argument followed here.
* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Chapter V, §6.
* J.-H. Eschenburg, *Lecture Notes on Symmetric Spaces*, §9, Theorem 9 and the Lemma after it.
-/

public section

open LieAlgebra Module NormedSpace

namespace LieEquiv.IsCartanInvolution

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L}

/-- **Moving an element of `𝔭` to commute with another.** For a Cartan involution `θ` and
elements `Y` and `H` of `𝔭`, some automorphism `k` of the Lie algebra commuting with `θ` makes
`k Y` commute with `H`. -/
theorem exists_lieEquiv_lie_eq_zero (hθ : θ.IsCartanInvolution) {Y H : L} (hY : Y ∈ θ.cartanP)
    (hH : H ∈ θ.cartanP) : ∃ k : L ≃ₗ⁅ℝ⁆ L, k.conj θ = θ ∧ ⁅k Y, H⁆ = 0 := by
  -- The proof runs in the inner product space structure `B_θ` on `L`, which exists only inside
  -- this proof (as an instance it would clash with the Lie algebra's additive group).
  have := hθ.finiteDimensional
  -- The twisted Killing form `B_θ` as an inner product on `L`.
  let core : InnerProductSpace.Core ℝ L :=
    { inner x y := θ.twistedKillingForm x y
      conj_inner_symm x y := by simp [hθ.isSymm_twistedKillingForm.eq y x]
      re_inner_nonneg x := hθ.posDef_twistedKillingForm.nonneg x
      add_left x y z := by simp
      smul_left x y r := by simp
      definite x hx := hθ.posDef_twistedKillingForm.anisotropic x hx }
  let _ : NormedAddCommGroup L := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ L := InnerProductSpace.ofCore core.toCore
  have hinner (x y : L) : inner ℝ x y = θ.twistedKillingForm x y := rfl
  have : CompleteSpace L := FiniteDimensional.completeSpace ℝ L
  -- The bracket and `θ` as continuous linear maps.
  let br : L →L[ℝ] L →L[ℝ] L := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : Module.End ℝ L ≃ₗ[ℝ] (L →L[ℝ] L)).toLinearMap ∘ₗ
      (ad ℝ L : L →ₗ[ℝ] Module.End ℝ L))
  have hbr (x y : L) : br x y = ⁅x, y⁆ := by simp [br]
  let Θ : L →L[ℝ] L := LinearMap.toContinuousLinearMap (θ.toLinearEquiv : L →ₗ[ℝ] L)
  have hΘ (x : L) : Θ x = θ x := by simp [Θ]
  -- The compact set `S` of unitary operators preserving the bracket and commuting with `θ`.
  let S : Set (L →L[ℝ] L) :=
    {T | T ∈ unitary (L →L[ℝ] L) ∧ (∀ x y, T (br x y) = br (T x) (T y)) ∧ Commute Θ T}
  have hS : IsCompact S :=
    ContinuousLinearMap.isCompact_setOf_mem_unitary_map_apply_apply_commute br Θ
  -- For `X ∈ 𝔨`, `ad X` is a `B_θ`-skew derivation commuting with `θ`, so `exp (ad X)` maps `S`
  -- into itself.
  have hexpS (X : L) (hX : X ∈ θ.toLieHom.fixedSubalgebra) {T : L →L[ℝ] L} (hT : T ∈ S) :
      exp (br X) * T ∈ S := by
    have hθX : θ X = X := by simpa using hX
    refine ContinuousLinearMap.exp_mul_mem_setOf_mem_unitary_map_apply_apply_commute br ?_
      (fun a b ↦ by simpa only [hbr] using leibniz_lie X a b)
      (ContinuousLinearMap.ext fun x ↦ by
        simp only [hΘ, hbr, mul_apply_eq_comp, map_lie, hθX]) hT
    rw [skewAdjoint.mem_iff, ContinuousLinearMap.star_eq_adjoint, eq_comm,
      ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    have := (θ.ad_mem_skewAdjointSubmodule_twistedKillingForm hX) x y
    simp only [ad_apply, LinearMap.neg_apply] at this
    simp only [hinner, neg_apply, hbr, map_neg, LinearMap.neg_apply, this, neg_neg]
  -- A maximizer `u` of `B_θ(H, u Y)` on `S` is critical along each `exp (s ad X)`, `X ∈ 𝔨`:
  -- `B_θ(H, [X, u Y]) = B([X, u Y], H)` vanishes.
  let φ : (L →L[ℝ] L) →L[ℝ] ℝ := (innerSL ℝ H).comp (ContinuousLinearMap.apply ℝ L Y)
  obtain ⟨u, huS, hu⟩ := hS.exists_isMaxOn ⟨1, one_mem _, fun _ _ ↦ rfl, Commute.one_right Θ⟩
    φ.continuous.continuousOn
  have hvar (X : L) (hX : X ∈ θ.toLieHom.fixedSubalgebra) : killingForm ℝ L ⁅X, u Y⁆ H = 0 := by
    have h0 := hu.hasFDerivAt_apply_mul_eq_zero φ.hasFDerivAt fun s ↦ by
      simpa using hexpS (s • X) (SMulMemClass.smul_mem s hX) huS
    simp only [φ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      innerSL_apply_apply, mul_apply_eq_comp, hbr, hinner] at h0
    rwa [hθ.isSymm_twistedKillingForm.eq, twistedKillingForm_apply_of_mem_cartanP_right θ hH]
      at h0
  -- `u` commutes with `θ`, so `u Y ∈ 𝔭`.
  have hθu (x : L) : θ (u x) = u (θ x) := by
    simpa [mul_apply_eq_comp, hΘ] using congrArg (· x) huS.2.2.eq
  have huY : u Y ∈ θ.cartanP := by simp [mem_cartanP, hθu, mem_cartanP.mp hY]
  -- `u` is a Lie algebra automorphism commuting with `θ`.
  let e := Unitary.linearIsometryEquiv ⟨u, huS.1⟩
  have he (x : L) : e x = u x := congr($(Unitary.coe_linearIsometryEquiv_apply ⟨u, huS.1⟩) x)
  let k : L ≃ₗ⁅ℝ⁆ L :=
    { e.toLinearEquiv with
      map_lie' := fun {x y} ↦ by
        simpa only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap,
          LinearIsometryEquiv.coe_toLinearEquiv, he, hbr] using
          huS.2.1 x y }
  have hk (x : L) : k x = u x := by
    rw [← LieEquiv.coe_toLinearEquiv]
    simp [k, he]
  refine ⟨k, LieEquiv.ext fun x ↦ by rw [conj_apply, hk, ← hθu, ← hk, apply_symm_apply], ?_⟩
  rw [hk]
  exact hθ.lie_eq_zero_of_forall_killingForm_lie_eq_zero huY hH hvar

end LieEquiv.IsCartanInvolution

namespace LieEquiv.IsMaximalAbelianInP

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L} {𝔞 𝔞' : Submodule ℝ L}

/-- **`𝔭` is the union of the conjugates of `𝔞`.** For a Cartan involution `θ` and a maximal
abelian subspace `𝔞` of `𝔭`, every element `Y` of `𝔭` is carried into `𝔞` by an automorphism of
the Lie algebra commuting with `θ`. -/
theorem exists_lieEquiv_apply_mem (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (hθ : θ.IsCartanInvolution)
    {Y : L} (hY : Y ∈ θ.cartanP) : ∃ k : L ≃ₗ⁅ℝ⁆ L, k.conj θ = θ ∧ k Y ∈ 𝔞 := by
  -- Move `Y` to commute with a regular `H ∈ 𝔞`, whose centralizer in `𝔭` is `𝔞`.
  obtain ⟨H, hH𝔞, hH⟩ := h𝔞.exists_ker_ad_inf_cartanP_eq hθ
  obtain ⟨k, hk, hkY⟩ := hθ.exists_lieEquiv_lie_eq_zero hY (h𝔞.le_cartanP hH𝔞)
  refine ⟨k, hk, hH ▸ Submodule.mem_inf.mpr ⟨?_, ?_⟩⟩
  · rw [LinearMap.mem_ker, ad_apply, ← lie_skew, hkY, neg_zero]
  · rw [← hk, cartanP_conj]
    exact Submodule.mem_map_of_mem hY

/-- **Conjugacy of maximal abelian subspaces of `𝔭`.** For a Cartan involution `θ`, any two
maximal abelian subspaces `𝔞` and `𝔞'` of `𝔭` are carried onto each other by an automorphism of
the Lie algebra commuting with `θ`. -/
theorem exists_lieEquiv_map_eq (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (hθ : θ.IsCartanInvolution)
    (h𝔞' : θ.IsMaximalAbelianInP 𝔞') : ∃ k : L ≃ₗ⁅ℝ⁆ L, k.conj θ = θ ∧
      𝔞.map (k.toLinearEquiv : L →ₗ[ℝ] L) = 𝔞' := by
  -- An automorphism moving a regular element of `𝔞` into `𝔞'` carries `𝔞` onto `𝔞'`.
  obtain ⟨H, hH𝔞, hH⟩ := h𝔞.exists_ker_ad_inf_cartanP_eq hθ
  obtain ⟨k, hk, hkH⟩ := h𝔞'.exists_lieEquiv_apply_mem hθ (h𝔞.le_cartanP hH𝔞)
  exact ⟨k, hk, h𝔞.map_eq_of_apply_mem hH.le k (by rwa [hk]) hkH⟩

/-- **Maximal abelian subspaces of `𝔭` have the same dimension.** For a Cartan involution `θ`,
any two maximal abelian subspaces of `𝔭` have the same dimension. -/
theorem finrank_eq (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (hθ : θ.IsCartanInvolution)
    (h𝔞' : θ.IsMaximalAbelianInP 𝔞') : Module.finrank ℝ 𝔞 = Module.finrank ℝ 𝔞' := by
  obtain ⟨k, -, hk⟩ := h𝔞.exists_lieEquiv_map_eq hθ h𝔞'
  rw [← hk, LinearEquiv.finrank_map_eq]

end LieEquiv.IsMaximalAbelianInP
