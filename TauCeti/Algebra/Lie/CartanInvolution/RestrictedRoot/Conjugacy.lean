/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Regular
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Calculus.LocalExtr.Exponential
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.Analysis.Normed.Algebra.Derivation.Exponential

/-!
# Conjugacy of maximal abelian subspaces of `𝔭`

Let `θ` be a Cartan involution of a real Lie algebra `𝔤₀`, with `-1`-eigenspace `𝔭` and fixed
subalgebra `𝔨`, and let `𝔞` be a maximal abelian subspace of `𝔭`. Every element `Y` of `𝔭` is
carried into `𝔞` by an automorphism of `𝔤₀` commuting with `θ`, so `𝔭` is the union of the images
of `𝔞` under such automorphisms. Consequently any two maximal abelian subspaces of `𝔭` are carried
onto each other by an automorphism commuting with `θ`, and they have the same dimension: for a
fixed Cartan involution, `finrank ℝ 𝔞` does not depend on the choice of `𝔞`. This is the
independence of the real rank from `𝔞`; its independence from `θ` is the separate conjugacy of
Cartan involutions.

The proof is the nearest-point argument on a compact orbit. Make `𝔤₀` an inner product space with
the twisted Killing form `B_θ(x, y) = -B(x, θ y)`. Among the `B_θ`-unitary operators, those
preserving the bracket and commuting with `θ` form a compact set `S`, and `exp (ad X)` lies in `S`
for `X ∈ 𝔨`, because `ad X` is a `B_θ`-skew derivation commuting with `θ`. For `H ∈ 𝔭`, a
maximizer `u ∈ S` of `B_θ(H, u Y)` is critical along these one-parameter groups
(`IsCompact.exists_mem_forall_apply_mul_eq_zero`): `B([X, u Y], H) = 0` for every `X ∈ 𝔨`. Taking
`X = [u Y, H] ∈ 𝔨` gives `B(X, X) = 0`, and the Killing form is negative definite on `𝔨`, so `u Y`
commutes with `H`. For `H` regular in `𝔞`, whose centralizer in `𝔭` is `𝔞`, this puts `u Y` in `𝔞`.

The automorphisms obtained this way commute with `θ`; this file does not show that they lie in
the identity component `K_θ` of that group inside the inner automorphism group `Int(𝔤₀)`.

## Main results

* `LieEquiv.IsCartanInvolution.lie_eq_zero_of_forall_killingForm_lie_eq_zero`: two elements `Z`
  and `H` of `𝔭` with `B([X, Z], H) = 0` for every `X ∈ 𝔨` commute.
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

section OrderedField

variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [LieRing L]
  [LieAlgebra K L] {θ : L ≃ₗ⁅K⁆ L}

/-- **A critical point of `B(·, H)` along `𝔨` commutes with `H`.** For a Cartan involution `θ`, two
elements `Z` and `H` of `𝔭` with `B([X, Z], H) = 0` for every `X ∈ 𝔨` commute. -/
theorem lie_eq_zero_of_forall_killingForm_lie_eq_zero (hθ : θ.IsCartanInvolution) {Z H : L}
    (hZ : Z ∈ θ.cartanP) (hH : H ∈ θ.cartanP)
    (h : ∀ X ∈ θ.toLieHom.fixedSubalgebra, killingForm K L ⁅X, Z⁆ H = 0) : ⁅Z, H⁆ = 0 := by
  have hX := lie_mem_fixedSubalgebra_of_mem_cartanP hZ hH
  by_contra hne
  have hneg := hθ.killingForm_apply_self_neg_of_mem_fixedSubalgebra hX hne
  rw [← LieModule.traceForm_apply_lie_apply, h _ hX] at hneg
  exact hneg.false

end OrderedField

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L}

/-- **Moving an element of `𝔭` to commute with another.** For a Cartan involution `θ` and
elements `Y` and `H` of `𝔭`, some automorphism `k` of the Lie algebra commuting with `θ` makes
`k Y` commute with `H`. -/
theorem exists_lieEquiv_lie_eq_zero (hθ : θ.IsCartanInvolution) {Y H : L} (hY : Y ∈ θ.cartanP)
    (hH : H ∈ θ.cartanP) : ∃ k : L ≃ₗ⁅ℝ⁆ L, (∀ x, θ (k x) = k (θ x)) ∧ ⁅k Y, H⁆ = 0 := by
  -- The proof runs in the inner product space structure `B_θ` on `L`, which exists only inside
  -- this proof (as an instance it would clash with the Lie algebra's additive group), so its
  -- stages are not separate lemmas: build `B_θ`, the compact set `S`, its stability under
  -- `exp (ad X)` for `X ∈ 𝔨`, the critical point `u`, and finally the automorphism `u`.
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
  let +nondep : NormedAlgebra ℚ (L →L[ℝ] L) := .restrictScalars ℚ ℝ (L →L[ℝ] L)
  -- The bracket and `θ` as continuous linear maps.
  let br : L →L[ℝ] L →L[ℝ] L := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : Module.End ℝ L ≃ₗ[ℝ] (L →L[ℝ] L)).toLinearMap ∘ₗ
      (ad ℝ L : L →ₗ[ℝ] Module.End ℝ L))
  have hbr (x y : L) : br x y = ⁅x, y⁆ := by simp [br]
  let Θ : L →L[ℝ] L := LinearMap.toContinuousLinearMap (θ.toLinearEquiv : L →ₗ[ℝ] L)
  have hΘ (x : L) : Θ x = θ x := rfl
  -- The compact set `S` of unitary operators preserving the bracket and commuting with `θ`.
  let S : Set (L →L[ℝ] L) := unitary (L →L[ℝ] L) ∩
    ({T | ∀ x y, T (br x y) = br (T x) (T y)} ∩ {T | Θ * T = T * Θ})
  have hS : IsCompact S := by
    refine CStarRing.isCompact_unitary.inter_right (IsClosed.inter ?_ (isClosed_eq ?_ ?_))
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_eq (by fun_prop)
        (br.continuous₂.comp ((ContinuousLinearMap.apply ℝ L x).continuous.prodMk
          (ContinuousLinearMap.apply ℝ L y).continuous))
    all_goals fun_prop
  have h1S : (1 : L →L[ℝ] L) ∈ S := ⟨one_mem _, fun _ _ ↦ rfl, by simp⟩
  -- For `X ∈ 𝔨`, `ad X` is a `B_θ`-skew derivation commuting with `θ`, so `exp (ad X)` maps `S`
  -- into itself.
  have hexpS (X : L) (hX : X ∈ θ.toLieHom.fixedSubalgebra) {T : L →L[ℝ] L} (hT : T ∈ S) :
      exp (br X) * T ∈ S := by
    have hD : br X ∈ skewAdjoint (L →L[ℝ] L) := by
      rw [skewAdjoint.mem_iff, ContinuousLinearMap.star_eq_adjoint, eq_comm,
        ContinuousLinearMap.eq_adjoint_iff]
      intro x y
      have := (θ.ad_mem_skewAdjointSubmodule_twistedKillingForm hX) x y
      simp only [ad_apply, LinearMap.neg_apply] at this
      rw [neg_apply, hbr, hbr, hinner, hinner, map_neg, LinearMap.neg_apply, this, neg_neg]
    have hlie (x y : L) : exp (br X) (br x y) = br (exp (br X) x) (exp (br X) y) :=
      ContinuousLinearMap.exp_apply_apply_of_leibniz br (fun a b ↦ by
        simp only [hbr]; exact leibniz_lie X a b) x y
    have hcomm : Commute Θ (exp (br X)) := Commute.exp_right <| ContinuousLinearMap.ext fun x ↦ by
      simp only [hΘ, hbr, mul_apply_eq_comp, LieEquiv.map_lie, (by simpa using hX : θ X = X)]
    refine ⟨mul_mem (exp_mem_unitary_of_mem_skewAdjoint hD) hT.1, fun x y ↦ ?_, ?_⟩
    · rw [mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, hT.2.1, hlie]
    · rw [Set.mem_ofPred_eq, ← mul_assoc, hcomm.eq, mul_assoc, hT.2.2, mul_assoc]
  -- A maximizer `u` of `B_θ(H, u Y)` on `S` is critical along each `exp (s ad X)`, `X ∈ 𝔨`:
  -- `B_θ(H, [X, u Y]) = B([X, u Y], H)` vanishes.
  obtain ⟨u, huS, hu⟩ := hS.exists_mem_forall_apply_mul_eq_zero ⟨1, h1S⟩
    ((innerSL ℝ H).comp (ContinuousLinearMap.apply ℝ L Y))
    (𝒟 := br '' θ.toLieHom.fixedSubalgebra)
    (by rintro _ ⟨X, hX, rfl⟩ s T hT; simpa using hexpS (s • X) (SMulMemClass.smul_mem s hX) hT)
  have hvar (X : L) (hX : X ∈ θ.toLieHom.fixedSubalgebra) : killingForm ℝ L ⁅X, u Y⁆ H = 0 := by
    have h0 := hu (br X) ⟨X, hX, rfl⟩
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      innerSL_apply_apply, mul_apply_eq_comp, hbr, hinner] at h0
    rwa [hθ.isSymm_twistedKillingForm.eq, twistedKillingForm_apply_of_mem_cartanP_right θ hH]
      at h0
  -- Hence `u Y ∈ 𝔭` commutes with `H`.
  have huY : u Y ∈ θ.cartanP := by
    have h := congrArg (fun T : L →L[ℝ] L ↦ T Y) huS.2.2
    simp only [mul_apply_eq_comp, hΘ] at h
    rw [mem_cartanP, h, (mem_cartanP.mp hY), map_neg]
  -- `u` is a Lie algebra automorphism commuting with `θ`.
  let e := Unitary.linearIsometryEquiv ⟨u, huS.1⟩
  -- By construction `e` and the automorphism `k` built from it apply as `u`.
  have he (x : L) : e x = u x := rfl
  have hke (x y : L) : e ⁅x, y⁆ = ⁅e x, e y⁆ := by
    simpa only [he, hbr] using huS.2.1 x y
  let k : L ≃ₗ⁅ℝ⁆ L := { e.toLinearEquiv with map_lie' := fun {x y} ↦ hke x y }
  have hk (x : L) : k x = u x := rfl
  refine ⟨k, fun x ↦ ?_, ?_⟩
  · rw [hk, hk]
    simpa [mul_apply_eq_comp, hΘ] using congrArg (fun T : L →L[ℝ] L ↦ T x) huS.2.2
  · rw [hk]
    exact hθ.lie_eq_zero_of_forall_killingForm_lie_eq_zero huY hH hvar

end LieEquiv.IsCartanInvolution

namespace LieEquiv.IsMaximalAbelianInP

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L} {𝔞 𝔞' : Submodule ℝ L}

/-- **`𝔭` is the union of the conjugates of `𝔞`.** For a Cartan involution `θ` and a maximal
abelian subspace `𝔞` of `𝔭`, every element `Y` of `𝔭` is carried into `𝔞` by an automorphism of
the Lie algebra commuting with `θ`. -/
theorem exists_lieEquiv_apply_mem (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (hθ : θ.IsCartanInvolution)
    {Y : L} (hY : Y ∈ θ.cartanP) : ∃ k : L ≃ₗ⁅ℝ⁆ L, (∀ x, θ (k x) = k (θ x)) ∧ k Y ∈ 𝔞 := by
  -- Move `Y` to commute with a regular `H ∈ 𝔞`, whose centralizer in `𝔭` is `𝔞`.
  obtain ⟨H, hH𝔞, hH⟩ := h𝔞.exists_ker_ad_inf_cartanP_eq hθ
  obtain ⟨k, hk, hkY⟩ := hθ.exists_lieEquiv_lie_eq_zero hY (h𝔞.le_cartanP hH𝔞)
  refine ⟨k, hk, hH ▸ Submodule.mem_inf.mpr ⟨?_, ?_⟩⟩
  · rw [LinearMap.mem_ker, ad_apply, ← lie_skew, hkY, neg_zero]
  · rw [mem_cartanP, hk, mem_cartanP.mp hY, map_neg]

/-- **Conjugacy of maximal abelian subspaces of `𝔭`.** For a Cartan involution `θ`, any two
maximal abelian subspaces `𝔞` and `𝔞'` of `𝔭` are carried onto each other by an automorphism of
the Lie algebra commuting with `θ`. -/
theorem exists_lieEquiv_map_eq (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (hθ : θ.IsCartanInvolution)
    (h𝔞' : θ.IsMaximalAbelianInP 𝔞') : ∃ k : L ≃ₗ⁅ℝ⁆ L, (∀ x, θ (k x) = k (θ x)) ∧
      𝔞.map (k.toLinearEquiv : L →ₗ[ℝ] L) = 𝔞' := by
  -- An automorphism moving a regular element of `𝔞` into `𝔞'` carries `𝔞` onto `𝔞'`.
  obtain ⟨H, hH𝔞, hH⟩ := h𝔞.exists_ker_ad_inf_cartanP_eq hθ
  obtain ⟨k, hk, hkH⟩ := h𝔞'.exists_lieEquiv_apply_mem hθ (h𝔞.le_cartanP hH𝔞)
  have hconj : k.conj θ = θ := LieEquiv.ext fun x ↦ by
    rw [conj_apply, ← hk, LieEquiv.apply_symm_apply]
  exact ⟨k, hk, h𝔞.map_eq_of_apply_mem hH.le k (by rwa [hconj]) hkH⟩

/-- **Maximal abelian subspaces of `𝔭` have the same dimension.** For a Cartan involution `θ`,
any two maximal abelian subspaces of `𝔭` have the same dimension. -/
theorem finrank_eq (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (hθ : θ.IsCartanInvolution)
    (h𝔞' : θ.IsMaximalAbelianInP 𝔞') : Module.finrank ℝ 𝔞 = Module.finrank ℝ 𝔞' := by
  obtain ⟨k, -, hk⟩ := h𝔞.exists_lieEquiv_map_eq hθ h𝔞'
  rw [← hk, LinearEquiv.finrank_map_eq]

end LieEquiv.IsMaximalAbelianInP
