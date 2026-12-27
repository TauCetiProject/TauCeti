/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.HamiltonianReduction.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Gauge invariant functions on the level sets of the moment map

Let `κ` be an invariant symmetric form on a Lie algebra `L` over a field `K`, and let `𝔫` be a Lie
subalgebra. The Hamiltonian reduction of the space of connections `d + A dt` by `𝔫((t))` consists of
the classes of the functions in the normalizer of the ideal `I` of a level set of the moment map
(`TauCeti.CurrentAlgebra.levelIdeal`). This file describes both `I` and its normalizer through the
values of functions at connections.

* If `κ` is nondegenerate and `K` is infinite, then `I` consists of all functions which vanish at
  the connections in the level set
  (`TauCeti.CurrentAlgebra.mem_levelIdeal_iff_forall_evalConnection_eq_zero`). A linear projection
  of `L` onto `𝔫` gives a retraction of the space of connections onto the level set, and pullback
  along the retraction is the identity modulo `I`. Hence the normalizer consists of the functions
  which are invariant on the level set under the infinitesimal gauge transformations by `𝔫((t))`
  (`TauCeti.CurrentAlgebra.mem_normalizer_levelIdeal_iff_forall_evalFirstOrder`).
* In characteristic zero, and for a coisotropic ideal `I`, the functions in the normalizer are also
  invariant on the level set under the gauge transformations by the exponentials of the
  `ad`-nilpotent `x ∈ 𝔫((t))`
  (`TauCeti.CurrentAlgebra.evalConnection_expGauge_of_mem_normalizer`). Along the curve
  `s ↦ exp (s x)` the value of a function is a polynomial in `s`, whose derivative vanishes by
  infinitesimal invariance.

## Main results

* `TauCeti.CurrentAlgebra.ext_of_forall_evalConnection_eq`: functions on the space of connections
  are determined by their values.
* `TauCeti.CurrentAlgebra.mem_levelIdeal_iff_forall_evalConnection_eq_zero`: the ideal of the level
  set is its vanishing ideal.
* `TauCeti.CurrentAlgebra.mem_normalizer_levelIdeal_iff_forall_evalFirstOrder`: the normalizer
  consists of the functions which are invariant on the level set under the infinitesimal gauge
  transformations by `𝔫((t))`.
* `TauCeti.CurrentAlgebra.expGauge_mem_levelSet`: gauge transformations preserve a level set with
  coisotropic ideal.
* `TauCeti.CurrentAlgebra.evalConnection_expGauge_of_mem_normalizer`: functions in the normalizer
  are invariant on a level set with coisotropic ideal under the gauge transformations by the
  exponentials of the elements of `𝔫((t))`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. **103** (2007),
  §8.3.2.
* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §4.3.
-/

public section

noncomputable section

open Module TrivSqZeroExt
open scoped TensorProduct LaurentSeries

namespace TauCeti.CurrentAlgebra

open LaurentCoordinateAlgebra

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

variable {ι K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] (b : Basis ι K L)
  {κ : LinearMap.BilinForm K L} {𝔫 : LieSubalgebra K L} {A₀ : currentAlgebra K L}

/-! ### Functions vanishing on the level set -/

section VanishingIdeal

variable (κ 𝔫 A₀) in
/-- For a projection `p` of `L` onto `𝔫`, the functions `q_(i,j) - Φ_x` with
`x = t^(-1-j) ⊗ p (b i)` tend to zero as `j → -∞`. -/
private theorem exists_coord_sub_constraint_mem (p : L →ₗ[K] 𝔫) :
    ∀ U ∈ nhds (0 : LaurentCoordinateAlgebra ι K), ∃ N : ℕ, ∀ i, ∀ j < -(N : ℤ),
      coord i j - constraint b κ A₀ (HahnSeries.single (-1 - j) 1 ⊗ₜ (p (b i) : L)) ∈ U := by
  intro U hU
  obtain ⟨M, -, hM⟩ := LaurentCoordinateAlgebra.hasBasis_nhds_zero.mem_iff.1 hU
  obtain ⟨P, hP⟩ := exists_mem_orderSubmodule K L A₀
  refine ⟨max M (-P).toNat, fun i j hj ↦ hM ?_⟩
  rw [Set.mem_ofPred_eq, map_sub, proj_coord_of_lt i (by omega), constraint_apply, map_sub,
    proj_hamiltonian_eq_zero b (single_tmul_mem_orderSubmodule K L (by omega) 1 _),
    residueProductPairing_single_tmul_right, sub_sub_cancel,
    coeff_eq_zero_of_mem_orderSubmodule K L hP (by omega)]
  simp

variable [Infinite K]

/-- **Functions on connections are determined by their values**, over an infinite field and for a
nondegenerate form `κ`. -/
theorem ext_of_forall_evalConnection_eq (hκb : Function.Bijective κ)
    {g g' : LaurentCoordinateAlgebra ι K}
    (h : ∀ A : currentAlgebra K L, evalConnection b κ A g = evalConnection b κ A g') : g = g' :=
  ext_of_forall_eval_eq fun q hq ↦ by
    obtain ⟨A, hA⟩ := (connectionCoordinates_bijective (S := K) b hκb).2 q
    rw [← evalConnection_eq_eval b κ hA hq, h A]

/-- **The ideal of the level set is its vanishing ideal.** Over an infinite field and for a
nondegenerate form `κ`, a function lies in the closed ideal generated by the constraint functions
exactly when it vanishes at every connection in the level set. -/
theorem mem_levelIdeal_iff_forall_evalConnection_eq_zero (hκb : Function.Bijective κ)
    {g : LaurentCoordinateAlgebra ι K} :
    g ∈ levelIdeal b κ 𝔫 A₀ ↔ ∀ A ∈ levelSet κ 𝔫 A₀, evalConnection b κ A g = 0 := by
  refine ⟨fun hg A hA ↦ evalConnection_eq_zero_of_mem_levelIdeal b hA hg, fun hg ↦ ?_⟩
  -- Let `ρ` be the pullback along a retraction of the space of connections onto the level set.
  obtain ⟨p, hp⟩ := 𝔫.toSubmodule.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 𝔫.toSubmodule.injective_subtype)
  let ρ := lift (k := K) _ (exists_coord_sub_constraint_mem b κ 𝔫 A₀ p)
  -- Modulo the ideal, `ρ` is the identity on the coordinates, hence on all functions.
  have hρ : g - ρ g ∈ levelIdeal b κ 𝔫 A₀ :=
    sub_mem_of_forall_coord_sub_mem (φ := AlgHom.id K _) (isClosed_levelIdeal b κ 𝔫 A₀)
      continuous_id (continuous_lift _) (fun i j ↦ by
        rw [lift_coord, AlgHom.id_apply, sub_sub_cancel]
        exact constraint_mem_levelIdeal b
          (LieSubalgebra.tmul_mem_baseChange _ (p (b i)).property)) g
  -- The value of `ρ g` at a connection is the value of `g` at a connection in the level set.
  suffices ρ g = 0 by rwa [this, sub_zero] at hρ
  refine ext_of_forall_evalConnection_eq b hκb fun A ↦ ?_
  let _ : TopologicalSpace K := ⊥
  have : DiscreteTopology K := ⟨rfl⟩
  obtain ⟨A', hA'⟩ := (evalConnection_bijective b hκb).2
    ⟨(evalConnection b κ A).comp ρ, (continuous_evalConnection b κ A).comp (continuous_lift _)⟩
  have hA' : evalConnection b κ A' = (evalConnection b κ A).comp ρ := Subtype.ext_iff.1 hA'
  rw [map_zero, ← AlgHom.comp_apply, ← hA']
  refine hg A' (mem_levelSet_iff_forall_coeff.2 fun j y hy ↦ ?_)
  have h : κ (coeff K L j A') =
      κ (coeff K L j A) - κ (coeff K L j (A - A₀)) ∘ₗ 𝔫.toSubmodule.subtype ∘ₗ p :=
    b.ext fun i ↦ by
      have := AlgHom.congr_fun hA' (coord i j)
      rw [AlgHom.comp_apply, lift_coord] at this
      simpa [residueProductPairing_single_tmul_right] using this
  have hpy : p y = ⟨y, hy⟩ := LinearMap.congr_fun hp ⟨y, hy⟩
  simpa [hpy, sub_eq_zero] using LinearMap.congr_fun h y

/-- **The normalizer consists of the infinitesimally gauge invariant functions.** Over an infinite
field and for a nondegenerate form `κ`, a function lies in the normalizer of the ideal of the level
set exactly when, at every connection `d + A dt` in the level set, it does not change to first order
under the infinitesimal gauge transformations `x' + [A, x]` with `x ∈ 𝔫((t))`. -/
theorem mem_normalizer_levelIdeal_iff_forall_evalFirstOrder (hκb : Function.Bijective κ)
    (hκ : κ.lieInvariant L) (hκs : κ.IsSymm) {g : LaurentCoordinateAlgebra ι K} :
    g ∈ (affinePoisson b hκ hκs).normalizer (levelIdeal b κ 𝔫 A₀) ↔
      ∀ A ∈ levelSet κ 𝔫 A₀, ∀ x ∈ 𝔫.baseChange K⸨X⸩,
        evalFirstOrder b κ A (vectorFieldDerivation K L 1 x + ⁅A, x⁆) g =
          inl (evalConnection b κ A g) := by
  refine ⟨fun hg A hA x hx ↦
    evalFirstOrder_vectorFieldDerivation_add_lie_of_mem_normalizer b hκ hκs hg hA hx, fun h ↦ ?_⟩
  refine (mem_normalizer_levelIdeal_iff b hκ hκs).2 fun x hx ↦
    (mem_levelIdeal_iff_forall_evalConnection_eq_zero b hκb).2 fun A hA ↦ ?_
  have := h A hA x hx
  rw [evalFirstOrder_vectorFieldDerivation_add_lie b hκ hκs, add_eq_left] at this
  exact inr_injective (this.trans (inr_zero K).symm)

end VanishingIdeal

/-! ### Gauge transformations -/

section Gauge

variable (hκ : κ.lieInvariant L) (hκs : κ.IsSymm)

/-- If the ideal of the level set is coisotropic, the gauge transformations by the exponentials of
the currents in `𝔫` preserve the level set. -/
theorem expGauge_mem_levelSet [CharZero K]
    (hc : (affinePoisson b hκ hκs).IsCoisotropic (levelIdeal b κ 𝔫 A₀)) {A x : currentAlgebra K L}
    (hA : A ∈ levelSet κ 𝔫 A₀) (hx : x ∈ 𝔫.baseChange K⸨X⸩) :
    (vectorFieldDerivation K L 1).expGauge x A ∈ levelSet κ 𝔫 A₀ := by
  -- All terms of the series are orthogonal to `𝔫((t))`.
  have h (n : ℕ) : ∀ y ∈ 𝔫.baseChange K⸨X⸩, residueProductPairing K L κ
      ((LieAlgebra.ad K (currentAlgebra K L) x ^ n) (⁅x, A⁆ - vectorFieldDerivation K L 1 x)) y =
        0 := by
    induction n with
    | zero =>
      intro y hy
      have := (isCoisotropic_levelIdeal_iff b hκ hκs hA).1 hc x hx y hy
      rw [← neg_eq_zero, ← LinearMap.neg_apply, ← map_neg] at this
      rwa [pow_zero, one_apply_eq_self, ← lie_skew, ← neg_add', add_comm]
    | succ n ih =>
      intro y hy
      rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply,
        lieInvariant_residueProductPairing K L hκ, ih _ ((𝔫.baseChange K⸨X⸩).lie_mem hx hy),
        neg_zero]
  refine mem_levelSet_iff.2 fun y hy ↦ ?_
  by_cases hxn : IsNilpotent (LieAlgebra.ad K (currentAlgebra K L) x)
  swap
  · rw [LieDerivation.expGauge_of_not_isNilpotent _ hxn, mem_levelSet_iff.1 hA y hy]
  obtain ⟨N, hN⟩ := hxn
  rw [LieDerivation.expGauge_eq_sum _ hN, add_sub_right_comm, map_add, LinearMap.add_apply,
    mem_levelSet_iff.1 hA y hy, zero_add, map_sum, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun n _ ↦ by rw [map_smul, LinearMap.smul_apply, h n y hy, smul_zero]

section Curve

variable [CharZero K] {S T : Type*} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

variable (S) in
/-- The extension of the coefficients of currents from `K` to `S`. -/
private abbrev extendCurrent : currentAlgebra K L →ₗ⁅K⁆ S⸨X⸩ ⊗[K] L :=
  LieAlgebra.ExtendScalars.map (HahnSeries.mapAlgHom (Algebra.ofId K S)) LieHom.id

/-- The connection obtained from `d + A dt` by the gauge transformation `exp (s x)`, over an algebra
containing `s`. -/
private def curve (A x : currentAlgebra K L) (s : S) : S⸨X⸩ ⊗[K] L :=
  (Lie.Derivation.ofDerivation L (relativeLaurentSeriesDerivation K S)).expGauge
    ((HahnSeries.single 0 s : S⸨X⸩) • extendCurrent S x) (extendCurrent S A)

/-- The curve is natural in `s`. -/
private theorem map_curve (F : S →ₐ[K] T) {A x : currentAlgebra K L}
    (hx : IsNilpotent (LieAlgebra.ad K (currentAlgebra K L) x)) (s : S) :
    LieAlgebra.ExtendScalars.map (HahnSeries.mapAlgHom F) LieHom.id (curve A x s) =
      curve A x (F s) := by
  rw [curve, Derivation.map_expGauge_of_isNilpotent _ (relativeLaurentSeriesDerivation_mapAlgHom F)
    (LieAlgebra.ExtendScalars.isNilpotent_ad_smul_map _ hx _),
    LieAlgebra.ExtendScalars.map_smulₛₗ, LieAlgebra.ExtendScalars.map_map,
    LieAlgebra.ExtendScalars.map_map, ← HahnSeries.mapAlgHom_comp, Algebra.comp_ofId,
    LieHom.comp_id, HahnSeries.mapAlgHom_single, curve]

/-- At a scalar the curve is a gauge transform over `K`. -/
private theorem curve_algebraMap {A x : currentAlgebra K L}
    (hx : IsNilpotent (LieAlgebra.ad K (currentAlgebra K L) x)) (s : K) :
    curve A x (algebraMap K S s) =
      extendCurrent S ((vectorFieldDerivation K L 1).expGauge (s • x) A) := by
  have hsx : IsNilpotent (LieAlgebra.ad K (currentAlgebra K L) (s • x)) := by
    rw [map_smul]
    exact hx.smul s
  have hs : extendCurrent S (s • x) =
      (HahnSeries.single 0 (algebraMap K S s) : S⸨X⸩) • extendCurrent S x := by
    rw [map_smul, ← algebraMap_smul S⸨X⸩ s, HahnSeries.algebraMap_apply, HahnSeries.C_apply]
  rw [vectorFieldDerivation_one, Derivation.map_expGauge_of_isNilpotent _
    (relativeLaurentSeriesDerivation_mapAlgHom (Algebra.ofId K S)) hsx, hs, curve]

/-- **First-order gauge transformations of connections.** Let `r` be an element of a commutative
`K`-algebra `S` with `r ^ 2 = 0`. Over `S`, the gauge transformation of `d + A dt` by `exp (r x)` is
`d + (A + r (⁅x, A⁆ - x')) dt`. -/
theorem expGauge_single_smul_map_of_sq_eq_zero (A x : currentAlgebra K L) {r : S}
    (hr : r ^ 2 = 0) :
    let φ : currentAlgebra K L →ₗ⁅K⁆ S⸨X⸩ ⊗[K] L :=
      LieAlgebra.ExtendScalars.map (HahnSeries.mapAlgHom (Algebra.ofId K S)) LieHom.id
    (Lie.Derivation.ofDerivation L (relativeLaurentSeriesDerivation K S)).expGauge
        ((HahnSeries.single 0 r : S⸨X⸩) • φ x) (φ A) =
      φ A + (HahnSeries.single 0 r : S⸨X⸩) • φ (⁅x, A⁆ - vectorFieldDerivation K L 1 x) := by
  intro φ
  have hr' : (HahnSeries.single 0 r : S⸨X⸩) ^ 2 = 0 := by
    rw [HahnSeries.single_pow, hr, HahnSeries.single_eq_zero]
  rw [Derivation.expGauge_smul_of_sq_eq_zero (by simp) hr', Lie.Derivation.ofDerivation_map _
      (relativeLaurentSeriesDerivation_mapAlgHom (Algebra.ofId K S)),
    ← vectorFieldDerivation_one, ← LieHom.map_lie, ← map_sub]

/-- The first-order variation of the curve is an infinitesimal gauge transformation. -/
private theorem curve_algebraMap_add {A x : currentAlgebra K L}
    (hx : IsNilpotent (LieAlgebra.ad K (currentAlgebra K L) x)) (s : K) {r : S} (hr : r ^ 2 = 0) :
    let A' := (vectorFieldDerivation K L 1).expGauge (s • x) A
    curve A x (algebraMap K S s + r) = extendCurrent S A' + (HahnSeries.single 0 r : S⸨X⸩) •
      extendCurrent S (vectorFieldDerivation K L 1 (-x) + ⁅A', -x⁆) := by
  intro A'
  have hA' : ⁅x, A'⁆ - vectorFieldDerivation K L 1 x =
      vectorFieldDerivation K L 1 (-x) + ⁅A', -x⁆ := by
    rw [map_neg, lie_neg, lie_skew, neg_add_eq_sub]
  have hadd : (HahnSeries.single 0 (algebraMap K S s + r) : S⸨X⸩) =
      HahnSeries.single 0 r + HahnSeries.single 0 (algebraMap K S s) := by
    rw [add_comm, HahnSeries.single_add]
  rw [curve, hadd, add_smul, LieDerivation.expGauge_add_of_lie_eq_zero _
    (by rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero])
    (LieAlgebra.ExtendScalars.isNilpotent_ad_smul_map _ hx _)
    (LieAlgebra.ExtendScalars.isNilpotent_ad_smul_map _ hx _), ← curve, curve_algebraMap hx,
    expGauge_single_smul_map_of_sq_eq_zero _ _ hr, hA']

end Curve

/-- **Functions in the normalizer are gauge invariant.** Suppose that the ideal of the level set is
coisotropic. On the level set, a function in the normalizer of the ideal has the same value at a
connection and at its gauge transform by `exp x`, for every `x ∈ 𝔫((t))`. The statement has content
for `ad`-nilpotent `x`; for other `x` the gauge transformation is the identity by convention. -/
theorem evalConnection_expGauge_of_mem_normalizer [CharZero K]
    (hc : (affinePoisson b hκ hκs).IsCoisotropic (levelIdeal b κ 𝔫 A₀))
    {g : LaurentCoordinateAlgebra ι K}
    (hg : g ∈ (affinePoisson b hκ hκs).normalizer (levelIdeal b κ 𝔫 A₀)) {A x : currentAlgebra K L}
    (hA : A ∈ levelSet κ 𝔫 A₀) (hx : x ∈ 𝔫.baseChange K⸨X⸩) :
    evalConnection b κ ((vectorFieldDerivation K L 1).expGauge x A) g = evalConnection b κ A g := by
  by_cases hxn : IsNilpotent (LieAlgebra.ad K (currentAlgebra K L) x)
  swap
  · rw [LieDerivation.expGauge_of_not_isNilpotent _ hxn]
  -- The value along the curve `exp (s x)` is a polynomial `G` in `s`.
  let G : Polynomial K := evalConnection b κ (curve A x Polynomial.X) g
  have hG {T : Type _} [CommRing T] [Algebra K T] (r : T) :
      Polynomial.aeval r G = evalConnection b κ (curve A x r) g := by
    rw [← AlgHom.comp_apply, ← evalConnection_map, map_curve _ hxn, Polynomial.aeval_X]
  have hext {T : Type _} [CommRing T] [Algebra K T] (u : currentAlgebra K L) :
      evalConnection b κ (extendCurrent T u) g = algebraMap K T (evalConnection b κ u g) :=
    AlgHom.congr_fun (evalConnection_map b κ (Algebra.ofId K T) u) g
  have hG₀ (s : K) :
      G.eval s = evalConnection b κ ((vectorFieldDerivation K L 1).expGauge (s • x) A) g := by
    rw [← Polynomial.coe_aeval_eq_eval, hG, ← Algebra.algebraMap_self_apply s,
      curve_algebraMap hxn, hext, Algebra.algebraMap_self_apply, Algebra.algebraMap_self_apply]
  -- Its derivative vanishes, because `g` is invariant to first order.
  have hG' : G.derivative = 0 := by
    refine Polynomial.funext fun s ↦ ?_
    have hε : (DualNumber.eps : DualNumber K) ^ 2 = 0 := by rw [sq, DualNumber.eps_mul_eps]
    have hsx : s • x ∈ 𝔫.baseChange K⸨X⸩ := by
      rw [← algebraMap_smul K⸨X⸩ s x]
      exact (𝔫.baseChange K⸨X⸩).smul_mem _ hx
    have h := hG (algebraMap K (DualNumber K) s + DualNumber.eps)
    rw [Polynomial.aeval_add_of_sq_eq_zero _ _ _ hε, Polynomial.aeval_algebraMap_apply,
      Polynomial.aeval_algebraMap_apply, curve_algebraMap_add hxn s hε,
      ← AlgHom.id_apply (R := K) (DualNumber.eps : DualNumber K),
      evalConnection_map_add_smul_map, AlgHom.comp_apply,
      evalFirstOrder_vectorFieldDerivation_add_lie_of_mem_normalizer b hκ hκs hg
        (expGauge_mem_levelSet b hκ hκs hc hA hsx) (neg_mem hx)] at h
    simpa [algebraMap_eq_inl] using congrArg TrivSqZeroExt.snd h
  have hG₁ := hG₀ 1
  have hG₂ := hG₀ 0
  rw [Polynomial.eq_C_of_derivative_eq_zero hG', Polynomial.eval_C] at hG₁ hG₂
  rw [one_smul] at hG₁
  rw [zero_smul, LieDerivation.expGauge_zero_left] at hG₂
  rw [← hG₁, hG₂]

end Gauge

end TauCeti.CurrentAlgebra
