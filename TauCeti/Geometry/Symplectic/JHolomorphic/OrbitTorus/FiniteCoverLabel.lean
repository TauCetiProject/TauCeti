/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Label
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.TwistSign
import TauCeti.Analysis.ODE.DysonSeries.SymmetricLoop
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The twisted signs of the finite covers of an orbit torus

Let `γ` be a closed orbit of period `d` of the suspension flow of a surface diffeomorphism and
`C = S¹ × γ` its orbit torus, the torus `ℂ ⧸ Λ` with periods `e (1, 0) = ℓ` and `e (0, 1) = d i`.
In a unitary trivialization of its normal line the normal operator of `C` is `∂s + i ∂t + S(t)`
for a `d`-periodic loop `S` of symmetric real-linear maps of `ℂ`, and its linearized return map is
`P = Ψ(d)`, for the propagator `Ψ` of `w' = i S(t) w`. Taubes's count of embedded
pseudoholomorphic curves also needs the twisted normal operators of the finite unbranched covers of
`C`: these carry the multiply covered tori, and the regularity of the count asks them to be
nondegenerate.

Every finite cover of `C` is a torus `ℂ ⧸ Λ'` for a sublattice `Λ' ≤ Λ` with a basis
`e' (1, 0) = k ℓ`, `e' (0, 1) = a ℓ + n d i`, `k, n > 0`
(`AddSubgroup.exists_addEquiv_apply_eq_intProd`, read through `e`): the cover wraps `k` times
around the circle and is the orbit torus of `γ` traversed `n` times, with return map `P ^ n`.
Its normal operator has the coefficients of `C`, pulled back. This file proves that its twisted
determinant signs (`TauCeti.torusTwistSign`) are the signs that the return map `P ^ n` prescribes
(`TauCeti.orbitTorusTwistSign`), whenever `det (1 - P ^ (2 n)) ≠ 0`
(`TauCeti.torusTwistSign_eq_orbitTorusTwistSign_pow`): `+` for the sign characters nontrivial on
the circle `k ℓ`, `sgn det (1 - P ^ n)` for the trivial character and `sgn det (1 + P ^ n)` for
the character nontrivial on the orbit `a ℓ + n d i` only. So the label of the cover, and with it
its local series, is the one that the iterated return map prescribes
(`TauCeti.X_mul_derivative_torusWeightSeries_torusTwistSign_of_cover`).

The proof chains three comparisons:

* the twisted signs of `C` are the signs of `P`, for every loop
  (`TauCeti.torusTwistSign_eq_orbitTorusTwistSign`), since `det (1 - P ^ 2)` divides
  `det (1 - P ^ (2 n))`;
* the twisted signs of a cover of any finite degree are the signs `TauCeti.coverTwistSign`
  prescribes from those of `C` (`TauCeti.torusTwistSign_eq_coverTwistSign`), at the twists of the
  cover that are nondegenerate, which they all are when `det (1 - P ^ (2 n)) ≠ 0`
  (`TauCeti.torusTwistSign_ne_zero_of_det_one_sub_pow_ne_zero`);
* the signs that `TauCeti.coverTwistSign` prescribes from those of `P` on the cover of `ℤ × ℤ`
  with basis `(k, 0)`, `(a, n)` are the signs of `P ^ n`
  (`TauCeti.coverTwistSign_orbitTorusTwistSign`), after reading the sublattice `Λ'` of `Λ` as a
  subgroup of `ℤ × ℤ` through `e` (`TauCeti.coverTwistSign_comp_addMonoidHomCongrLeft`).

## Main results

* `TauCeti.torusTwistSign_eq_orbitTorusTwistSign_pow`: the twisted signs of a finite cover of an
  orbit torus are the signs of the iterated return map.
* `TauCeti.X_mul_derivative_torusWeightSeries_torusTwistSign_of_cover`: the local series of the
  cover, with its label read off its twisted signs, is the local zeta factor of the iterated
  orbit.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127--158, Section 3 (the return maps `P ^ n` of the iterated orbits and their signs).
-/

public section

noncomputable section

open Bundle Complex ComplexConjugate Function Matrix
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

namespace TauCeti

/-! ### The lattice of a finite cover of an orbit torus -/

section Lattice

variable {ℓ d : ℝ} {Λ Λ' : AddSubgroup ℂ} {e : ℤ × ℤ ≃+ Λ} {e' : ℤ × ℤ ≃+ Λ'} {k n : ℕ} {a : ℤ}

/-- On the cover with periods `e' (1, 0) = k ℓ` and `e' (0, 1) = a ℓ + n d i` of the orbit torus
with periods `e (1, 0) = ℓ` and `e (0, 1) = d i`, the period `e' (m, j)` is `e (m k + j a, j n)`. -/
private theorem coe_addEquiv_eq_of_orbitTorusCover (he₁ : (e (1, 0) : ℂ) = ℓ)
    (he₂ : (e (0, 1) : ℂ) = d * I) (he'₁ : (e' (1, 0) : ℂ) = k * ℓ)
    (he'₂ : (e' (0, 1) : ℂ) = a * ℓ + n * d * I) (x : ℤ × ℤ) :
    (e' x : ℂ) = e (x.1 * k + x.2 * a, x.2 * n) := by
  obtain ⟨m, j⟩ := x
  have h := Λ'.subtype.apply_addEquiv_prod_int e' m j
  have h' := Λ.subtype.apply_addEquiv_prod_int e (m * k + j * a) (j * n)
  simp only [AddSubgroup.subtype_apply, he₁, he₂, he'₁, he'₂, zsmul_eq_mul] at h h'
  rw [h, h']
  push_cast
  ring

/-- The lattice of a cover of the orbit torus lies in the lattice of the orbit torus. -/
private theorem le_of_orbitTorusCover (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I)
    (he'₁ : (e' (1, 0) : ℂ) = k * ℓ) (he'₂ : (e' (0, 1) : ℂ) = a * ℓ + n * d * I) : Λ' ≤ Λ :=
  fun z hz ↦ by
    obtain ⟨x, hx⟩ := e'.surjective ⟨z, hz⟩
    rw [show z = e' x by rw [hx], coe_addEquiv_eq_of_orbitTorusCover he₁ he₂ he'₁ he'₂]
    exact (e _).property

/-- **The signs that the return map prescribes to a cover.** On the cover `Λ'` of the orbit torus
`Λ`, the signs that `TauCeti.coverTwistSign` prescribes from the signs of a return map `P` of
determinant one, read on `Λ` through its basis `e`, are the signs of `P ^ n`, read on `Λ'` through
its basis `e'`, as soon as `det (1 - P ^ (2 n)) ≠ 0`. This reads the cover `Λ'` of `Λ` as the
subgroup of `ℤ × ℤ` with basis `(k, 0)`, `(a, n)`, to which
`TauCeti.coverTwistSign_orbitTorusTwistSign` applies. -/
private theorem coverTwistSign_orbitTorusTwistSign_of_orbitTorusCover
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hdet : P.det = 1) (hP : (1 - P ^ (2 * n)).det ≠ 0)
    (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I) (he'₁ : (e' (1, 0) : ℂ) = k * ℓ)
    (he'₂ : (e' (0, 1) : ℂ) = a * ℓ + n * d * I) (hΛ : Λ' ≤ Λ) (φ : Λ' →+ ZMod 2) :
    coverTwistSign (Λ'.addSubgroupOf Λ) (orbitTorusTwistSign P ∘ e.symm.addMonoidHomCongrLeft)
        (φ.comp (AddSubgroup.addSubgroupOfEquivOfLe hΛ).toAddMonoidHom) =
      orbitTorusTwistSign (P ^ n) (φ.comp e'.toAddMonoidHom) := by
  -- The preimage `H` of `Λ'` in `ℤ × ℤ`, identified with `Λ'.addSubgroupOf Λ` by `g`, the
  -- restriction of `e`, and with `ℤ × ℤ` by `f`, through `e'`.
  set H := (Λ'.addSubgroupOf Λ).comap e.toAddMonoidHom
  have hbij : Bijective (e.toAddMonoidHom.addSubgroupComap (Λ'.addSubgroupOf Λ)) :=
    ⟨AddMonoidHom.addSubgroupComap_injective _ _ e.injective,
      AddMonoidHom.addSubgroupComap_surjective _ _ e.surjective⟩
  set g : H ≃+ Λ'.addSubgroupOf Λ := AddEquiv.ofBijective _ hbij with hg_def
  let f : ℤ × ℤ ≃+ H := e'.trans ((AddSubgroup.addSubgroupOfEquivOfLe hΛ).symm.trans g.symm)
  have hf (x : ℤ × ℤ) : (f x : ℤ × ℤ) = (x.1 * k + x.2 * a, x.2 * n) := by
    refine e.injective (Subtype.ext ?_)
    rw [← coe_addEquiv_eq_of_orbitTorusCover he₁ he₂ he'₁ he'₂]
    have hg (y : H) : (e y : ℂ) = ((g y : Λ) : ℂ) := by
      rw [hg_def, AddEquiv.ofBijective_apply]
      exact congrArg Subtype.val (AddMonoidHom.addSubgroupComap_apply_coe _ _ y).symm
    simp [hg, f]
  rw [coverTwistSign_comp_addMonoidHomCongrLeft,
    coverTwistSign_orbitTorusTwistSign hdet f (k := k) (a := a) (by simp [hf]) (by simp [hf]) hP]
  congr 1
  ext x
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  -- `g` is the restriction of `e`, and `f` lands on `g.symm` of the point `e' x` of `Λ'`.
  have hgf : e.toAddMonoidHom.addSubgroupComap (Λ'.addSubgroupOf Λ) (f x) =
      (AddSubgroup.addSubgroupOfEquivOfLe hΛ).symm (e' x) :=
    AddEquiv.ofBijective_apply_symm_apply _ hbij
  rw [hgf, AddEquiv.apply_symm_apply]

end Lattice

/-! ### The twisted signs and the local series of a cover -/

/-- The return map `Ψ(d)` of `w' = i S(t) w` for a continuous loop `S` of symmetric maps has
determinant one in the basis `(1, i)` (`TauCeti.det_dysonSeriesLeft_eq_one`). -/
private theorem det_toMatrix_dysonSeriesLeft_eq_one {S : ℝ → ℂ →L[ℝ] ℂ} (hS : Continuous S)
    (hsym : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫) (d : ℝ) :
    (LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
        ℂ →ₗ[ℝ] ℂ)).det = 1 := by
  rw [LinearMap.det_toMatrix]
  exact det_dysonSeriesLeft_eq_one hS hsym d

variable {ℓ d : ℝ} {Λ Λ' : AddSubgroup ℂ} [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule]
  [DiscreteTopology Λ'] [IsZLattice ℝ Λ'.toIntSubmodule]
  (A' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ') ℂ (Trivial (ℂ ⧸ Λ') ℂ)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {e : ℤ × ℤ ≃+ Λ} {e' : ℤ × ℤ ≃+ Λ'}

/-- **The twisted signs of a finite cover of an orbit torus are the signs of the iterated return
map.** Let `ℂ ⧸ Λ` be the orbit torus with periods `e (1, 0) = ℓ` and `e (0, 1) = d i`, whose
normal operator `∂bar + ν + μ conj`, with smooth coefficients, is the orbit-torus operator of a
loop `S` of symmetric real-linear maps of `ℂ`: `S (Im z) w = 2 (ν z w + μ z conj w)`. Let `P` be
the matrix in the basis `(1, i)` of the return map `Ψ(d)` of `w' = i S(t) w`. Let `ℂ ⧸ Λ'` be the
finite cover with periods `e' (1, 0) = k ℓ` and `e' (0, 1) = a ℓ + n d i`, the orbit torus of the
orbit traversed `n` times, whose normal operator has the coefficients `ν'`, `μ'` pulled back from
`ν`, `μ`. If `det (1 - P ^ (2 n)) ≠ 0`, then for every sign character `φ` of `Λ'` the
determinant sign of the operator of the cover twisted by `φ` is the sign
`TauCeti.orbitTorusTwistSign (P ^ n) (φ ∘ e')` that the return map `P ^ n` prescribes: `+` for `φ`
nontrivial on the circle `k ℓ`, `sgn det (1 - P ^ n)` for the trivial character and
`sgn det (1 + P ^ n)` for the character nontrivial on the orbit only. -/
theorem torusTwistSign_eq_orbitTorusTwistSign_pow (hp : 1 < p) (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ)
    (hd : 0 < d) (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I)
    {S : ℝ → ℂ →L[ℝ] ℂ} (hsym : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫) {ν μ : ℂ ⧸ Λ → ℂ}
    (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
    (hνμ : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w)) {ν' μ' : ℂ ⧸ Λ' → ℂ}
    (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')
    (hν'_eq : ∀ z : ℂ, ν' z = ν z) (hμ'_eq : ∀ z : ℂ, μ' z = μ z) {k n : ℕ} {a : ℤ}
    (he'₁ : (e' (1, 0) : ℂ) = k * ℓ) (he'₂ : (e' (0, 1) : ℂ) = a * ℓ + n * d * I)
    (hP : (1 - LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
        ℂ →ₗ[ℝ] ℂ) ^ (2 * n)).det ≠ 0)
    (φ : Λ' →+ ZMod 2) :
    torusTwistSign A' hν' hμ' hp hp_top φ =
      orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
          ℂ →ₗ[ℝ] ℂ) ^ n) (φ.comp e'.toAddMonoidHom) := by
  set P := LinearMap.toMatrix basisOneI basisOneI
    ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
      ℂ →ₗ[ℝ] ℂ)
  have hS := contDiff_of_apply_im_eq_two_mul hν hμ hνμ
  have hper := periodic_of_apply_im_eq_two_mul (he₂ ▸ (e (0, 1)).property) hνμ
  have hνμ' (z : ℂ) (w : ℂ) : S z.im w = 2 * (ν' z * w + μ' z * conj w) := by
    rw [hν'_eq, hμ'_eq, hνμ]
  have hn : 0 < n := Nat.pos_of_ne_zero fun hn ↦ hP (by simp [hn])
  have hk : 0 < k := Nat.pos_of_ne_zero fun hk ↦ by
    have h : e' (1, 0) = 0 := Subtype.ext (by rw [he'₁, hk]; simp)
    simp at h
  have hΛ := le_of_orbitTorusCover he₁ he₂ he'₁ he'₂
  -- Every twist of the cover is nondegenerate.
  have hφ := torusTwistSign_ne_zero_of_det_one_sub_pow_ne_zero A' hν' hμ' hp hp_top hℓ hd hsym
    (hS.of_le (by simp)) hper hνμ' hk hn a e' he'₁ he'₂ hP φ
  -- The twisted signs of the orbit torus, in any atlas, are the signs of `P`, as
  -- `det (1 - P ^ 2) ≠ 0`.
  let A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ) :=
    Classical.choice FiniteBundleAtlas.nonempty
  have hP₂ : (1 - P ^ 2).det ≠ 0 := det_one_sub_pow_ne_zero_of_mul hP
  rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ) - P ^ 2 = (1 - P) * (1 + P) by noncomm_ring,
    det_mul] at hP₂
  have hs : torusTwistSign A hν hμ hp hp_top =
      orbitTorusTwistSign P ∘ e.symm.addMonoidHomCongrLeft := funext fun χ ↦ by
    rw [Function.comp_apply, torusTwistSign_eq_orbitTorusTwistSign A hp hp_top hℓ hd he₁ he₂ hsym
      hν hμ hνμ ((forall_orbitTorusTwistSign_ne_zero_iff P).2
        ⟨left_ne_zero_of_mul hP₂, right_ne_zero_of_mul hP₂⟩ _),
      AddEquiv.addMonoidHomCongrLeft_apply, AddEquiv.symm_symm, AddEquiv.toAddMonoidHom_eq_coe]
  rw [torusTwistSign_eq_coverTwistSign A A' hν hμ hν' hμ' hΛ hν'_eq hμ'_eq hp hp_top hφ, hs,
    coverTwistSign_orbitTorusTwistSign_of_orbitTorusCover
      (det_toMatrix_dysonSeriesLeft_eq_one hS.continuous hsym d) hP he₁ he₂ he'₁ he'₂]

open PowerSeries in
/-- **The local series of a finite cover of an orbit torus is the local zeta factor of the
iterated orbit.** Under the hypotheses of `TauCeti.torusTwistSign_eq_orbitTorusTwistSign_pow`,
suppose that no iterate of the return map `P ^ n` of the cover has the eigenvalue `1`. Then the
local series `f = f_(σ, i)` of the cover, with its label read off the twisted determinant signs of
its normal operator, `σ` the untwisted sign and `i` the twist label of the four signs, satisfies
`t f' = f ∑_{j ≥ 1} sgn det (1 - (P ^ n) ^ j) t ^ j`. -/
theorem X_mul_derivative_torusWeightSeries_torusTwistSign_of_cover [Module.Free ℤ Λ']
    [Module.Finite ℤ Λ'] (hrank : Module.finrank ℤ Λ' = 2) (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hℓ : 0 < ℓ) (hd : 0 < d) (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I)
    {S : ℝ → ℂ →L[ℝ] ℂ} (hsym : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫) {ν μ : ℂ ⧸ Λ → ℂ}
    (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
    (hνμ : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w)) {ν' μ' : ℂ ⧸ Λ' → ℂ}
    (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')
    (hν'_eq : ∀ z : ℂ, ν' z = ν z) (hμ'_eq : ∀ z : ℂ, μ' z = μ z) {k n : ℕ} {a : ℤ}
    (he'₁ : (e' (1, 0) : ℂ) = k * ℓ) (he'₂ : (e' (0, 1) : ℂ) = a * ℓ + n * d * I)
    (hP : ∀ j ≠ 0, (1 - (LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
        ℂ →ₗ[ℝ] ℂ) ^ n) ^ j).det ≠ 0) :
    X * d⁄dX (torusWeightSeries (decide (torusTwistSign A' hν' hμ' hp hp_top 0 = 1))
        (twistLabel hrank (torusTwistSign A' hν' hμ' hp hp_top))) =
      torusWeightSeries (decide (torusTwistSign A' hν' hμ' hp hp_top 0 = 1))
          (twistLabel hrank (torusTwistSign A' hν' hμ' hp hp_top)) *
        mk fun j ↦ if j = 0 then 0 else (SignType.sign (1 - (LinearMap.toMatrix basisOneI basisOneI
          ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
            ℂ →ₗ[ℝ] ℂ) ^ n) ^ j).det : ℤ) := by
  set P := LinearMap.toMatrix basisOneI basisOneI
    ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
      ℂ →ₗ[ℝ] ℂ)
  -- All four twisted signs of the cover are the signs of `P ^ n`, read through the basis `e'`.
  have hs : torusTwistSign A' hν' hμ' hp hp_top =
      orbitTorusTwistSign (P ^ n) ∘ e'.symm.addMonoidHomCongrLeft := funext fun φ ↦ by
    rw [Function.comp_apply, torusTwistSign_eq_orbitTorusTwistSign_pow A' hp hp_top hℓ hd he₁ he₂
      hsym hν hμ hνμ hν' hμ' hν'_eq hμ'_eq he'₁ he'₂ (by rw [pow_mul']; exact hP 2 two_ne_zero),
      AddEquiv.addMonoidHomCongrLeft_apply, AddEquiv.symm_symm, AddEquiv.toAddMonoidHom_eq_coe]
  have hdet : (P ^ n).det = 1 := by
    rw [det_pow, det_toMatrix_dysonSeriesLeft_eq_one
      (contDiff_of_apply_im_eq_two_mul hν hμ hνμ).continuous hsym d, one_pow]
  rw [hs]
  exact X_mul_derivative_torusWeightSeries_orbitTorusTwistSign_comp hrank e' hdet hP

end TauCeti
