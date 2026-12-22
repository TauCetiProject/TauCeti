/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# The torus `ℝ / pℤ × ℝ / qℤ` as the quotient of `ℂ` by a rectangular lattice

For positive periods `p` and `q`, the rectangular lattice `Λ = pℤ + qiℤ` of `ℂ`
(`TauCeti.rectangularLattice p q`) is the period lattice of the period pair `(p, q i)`. The map
`z ↦ ([Re z], [Im z])` induces an additive isomorphism `ℂ ⧸ Λ ≃ ℝ / pℤ × ℝ / qℤ`
(`TauCeti.rectangularLatticeQuotientAddEquiv`), which is a `C^n` diffeomorphism for every `n`,
analytic included (`TauCeti.rectangularLatticeQuotientDiffeomorph`), for the quotient manifold
structure of `ℂ ⧸ Λ`, modelled on `ℂ` as a real space, and the product of the circle manifolds.
Both directions are read through the covering maps `ℂ → ℂ ⧸ Λ` and `ℝ × ℝ → ℝ / pℤ × ℝ / qℤ`, which
are local diffeomorphisms; along them the isomorphism is the real-linear identification
`ℂ ≃ ℝ × ℝ`, `z ↦ (Re z, Im z)`.

## Main definitions

* `TauCeti.rectangularPeriodPair p q`: the period pair `(p, q i)`.
* `TauCeti.rectangularLattice p q`: the lattice `pℤ + qiℤ` of `ℂ`, the period lattice of
  `TauCeti.rectangularPeriodPair p q` (`TauCeti.rectangularLattice_eq`).
* `TauCeti.rectangularLatticeEquivProd p q`: the coordinates `Λ ≃+ ℤ × ℤ` in the basis `(p, q i)`.
* `TauCeti.rectangularLatticeQuotientAddEquiv p q`: the isomorphism `ℂ ⧸ Λ ≃ ℝ / pℤ × ℝ / qℤ`,
  `[z] ↦ ([Re z], [Im z])`.
* `TauCeti.rectangularLatticeQuotientDiffeomorph p q n`: the same map as a `C^n` diffeomorphism.

## Main results

* `TauCeti.mem_rectangularLattice_iff`: `z ∈ Λ` exactly when `[Re z] = 0` and `[Im z] = 0`;
  `TauCeti.mem_rectangularLattice_iff_exists_int`: `z ∈ Λ` exactly when `z = m p + n q i` for
  integers `m` and `n`.
* `TauCeti.ofReal_mem_rectangularLattice`, `TauCeti.ofReal_mul_I_mem_rectangularLattice`: the
  generators `p` and `q i` lie in `Λ`.
* `TauCeti.rectangularLatticeQuotientAddEquiv_mk`,
  `TauCeti.rectangularLatticeQuotientAddEquiv_symm_mk`: the isomorphism and its inverse on
  representatives.
* `TauCeti.hasMFDerivAt_rectangularLatticeQuotientAddEquiv`: its derivative at every point is
  `z ↦ (Re z, Im z)`.
* `TauCeti.mfderiv_rectangularLatticeQuotientAddEquiv`: the same, stated for `mfderiv`.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §1 (tori `ℂ ⧸ Λ` as Riemann surfaces).
-/

public section

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace TauCeti

variable (p q : ℝ)

/-- The additive map `z ↦ ([Re z], [Im z])` from `ℂ` onto `ℝ / pℤ × ℝ / qℤ`. -/
private def addCircleProdMk : ℂ →+ AddCircle p × AddCircle q :=
  ((QuotientAddGroup.mk' _).comp Complex.reAddGroupHom).prod
    ((QuotientAddGroup.mk' _).comp Complex.imAddGroupHom)

private theorem addCircleProdMk_apply (z : ℂ) :
    addCircleProdMk p q z = ((z.re : AddCircle p), (z.im : AddCircle q)) :=
  (rfl)

private theorem addCircleProdMk_surjective : Surjective (addCircleProdMk p q) := by
  rintro ⟨a, b⟩
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective b
  exact ⟨⟨s, t⟩, rfl⟩

variable [hp : Fact (0 < p)] [hq : Fact (0 < q)]

/-- The period pair `(p, q i)`, whose period lattice is `TauCeti.rectangularLattice p q`. -/
def rectangularPeriodPair : PeriodPair where
  ω₁ := p
  ω₂ := q * Complex.I
  indep := LinearIndependent.pair_iff.2 fun s t h ↦ by
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [Complex.real_smul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im,
      Complex.zero_re, Complex.zero_im] at hre him
    exact ⟨(mul_eq_zero.1 (by linarith)).resolve_right hp.out.ne',
      (mul_eq_zero.1 (by linarith)).resolve_right hq.out.ne'⟩

@[simp]
theorem rectangularPeriodPair_ω₁ : (rectangularPeriodPair p q).ω₁ = p :=
  (rfl)

@[simp]
theorem rectangularPeriodPair_ω₂ : (rectangularPeriodPair p q).ω₂ = q * Complex.I :=
  (rfl)

/-- The rectangular lattice `pℤ + qiℤ` of `ℂ`, the period lattice of the period pair `(p, q i)`.
The quotient `ℂ ⧸ (pℤ + qiℤ)` is the torus `ℝ / pℤ × ℝ / qℤ`
(`TauCeti.rectangularLatticeQuotientAddEquiv`). -/
def rectangularLattice : AddSubgroup ℂ :=
  (rectangularPeriodPair p q).lattice.toAddSubgroup

/-- The rectangular lattice is the period lattice of `TauCeti.rectangularPeriodPair p q`, so the
`PeriodPair` API (Weierstrass functions, lattice bases) applies to it. -/
theorem rectangularLattice_eq :
    rectangularLattice p q = (rectangularPeriodPair p q).lattice.toAddSubgroup :=
  (rfl)

/-- A complex number lies in the lattice `pℤ + qiℤ` exactly when it is `m p + n q i` for integers
`m` and `n`. -/
theorem mem_rectangularLattice_iff_exists_int {z : ℂ} :
    z ∈ rectangularLattice p q ↔ ∃ m n : ℤ, m * p + n * (q * Complex.I) = z :=
  PeriodPair.mem_lattice

/-- The period `p` lies in the lattice `pℤ + qiℤ`. -/
theorem ofReal_mem_rectangularLattice : (p : ℂ) ∈ rectangularLattice p q :=
  (rectangularPeriodPair p q).ω₁_mem_lattice

/-- The period `q i` lies in the lattice `pℤ + qiℤ`. -/
theorem ofReal_mul_I_mem_rectangularLattice : (q : ℂ) * Complex.I ∈ rectangularLattice p q :=
  (rectangularPeriodPair p q).ω₂_mem_lattice

/-- The coordinates of the lattice `pℤ + qiℤ` in its basis `(p, q i)`: the isomorphism
`pℤ + qiℤ ≃+ ℤ × ℤ` whose inverse sends `(m, n)` to `m p + n q i`
(`TauCeti.coe_rectangularLatticeEquivProd_symm_apply`). It is `PeriodPair.latticeEquivProd` of the
period pair `(p, q i)`. -/
def rectangularLatticeEquivProd : rectangularLattice p q ≃+ ℤ × ℤ :=
  (AddEquiv.addSubgroupCongr (rectangularLattice_eq p q)).trans
    (rectangularPeriodPair p q).latticeEquivProd.toAddEquiv

/-- The lattice vector with coordinates `(m, n)` in the basis `(p, q i)` is `m p + n q i`. -/
@[simp]
theorem coe_rectangularLatticeEquivProd_symm_apply (v : ℤ × ℤ) :
    ((rectangularLatticeEquivProd p q).symm v : ℂ) = v.1 * p + v.2 * (q * Complex.I) :=
  (rectangularPeriodPair p q).latticeEquiv_symm_apply v

instance : DiscreteTopology (rectangularLattice p q) :=
  inferInstanceAs (DiscreteTopology (rectangularPeriodPair p q).lattice)

instance : IsZLattice ℝ (rectangularLattice p q).toIntSubmodule :=
  inferInstanceAs (IsZLattice ℝ (rectangularPeriodPair p q).lattice)

/-- A complex number lies in the lattice `pℤ + qiℤ` exactly when its real part vanishes in
`ℝ / pℤ` and its imaginary part in `ℝ / qℤ`, that is, when they are integer multiples of `p` and
`q`. -/
theorem mem_rectangularLattice_iff {z : ℂ} :
    z ∈ rectangularLattice p q ↔ (z.re : AddCircle p) = 0 ∧ (z.im : AddCircle q) = 0 := by
  rw [rectangularLattice, Submodule.mem_toAddSubgroup, PeriodPair.mem_lattice]
  simp only [AddCircle.coe_eq_zero_iff, zsmul_eq_mul]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨⟨m, by simp [rectangularPeriodPair]⟩, ⟨n, by simp [rectangularPeriodPair]⟩⟩
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    exact ⟨m, n, Complex.ext (by simp [rectangularPeriodPair, hm])
      (by simp [rectangularPeriodPair, hn])⟩

/-- The lattice `pℤ + qiℤ` is the kernel of `z ↦ ([Re z], [Im z])`. -/
private theorem rectangularLattice_eq_ker :
    rectangularLattice p q = (addCircleProdMk p q).ker := by
  ext z
  rw [mem_rectangularLattice_iff, AddMonoidHom.mem_ker, addCircleProdMk_apply, Prod.mk_eq_zero]

/-- **The torus `ℝ / pℤ × ℝ / qℤ` is the complex torus `ℂ ⧸ (pℤ + qiℤ)`.** The map
`[z] ↦ ([Re z], [Im z])` is an additive isomorphism
(`TauCeti.rectangularLatticeQuotientAddEquiv_mk`,
`TauCeti.rectangularLatticeQuotientAddEquiv_symm_mk`); it is a diffeomorphism
(`TauCeti.rectangularLatticeQuotientDiffeomorph`). -/
def rectangularLatticeQuotientAddEquiv : ℂ ⧸ rectangularLattice p q ≃+ AddCircle p × AddCircle q :=
  (QuotientAddGroup.quotientAddEquivOfEq (rectangularLattice_eq_ker p q)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (addCircleProdMk_surjective p q))

@[simp]
theorem rectangularLatticeQuotientAddEquiv_mk (z : ℂ) :
    rectangularLatticeQuotientAddEquiv p q z = ((z.re : AddCircle p), (z.im : AddCircle q)) :=
  (rfl)

@[simp]
theorem rectangularLatticeQuotientAddEquiv_symm_mk (s t : ℝ) :
    (rectangularLatticeQuotientAddEquiv p q).symm ((s : AddCircle p), (t : AddCircle q)) =
      ((⟨s, t⟩ : ℂ) : ℂ ⧸ rectangularLattice p q) :=
  (AddEquiv.symm_apply_eq _).2 (rectangularLatticeQuotientAddEquiv_mk p q ⟨s, t⟩).symm

/-- Along the covering maps `ℂ → ℂ ⧸ (pℤ + qiℤ)` and `ℝ × ℝ → ℝ / pℤ × ℝ / qℤ`, the isomorphism
`TauCeti.rectangularLatticeQuotientAddEquiv` is the identification `z ↦ (Re z, Im z)` of `ℂ` with
`ℝ × ℝ`. -/
theorem rectangularLatticeQuotientAddEquiv_comp_mk :
    rectangularLatticeQuotientAddEquiv p q ∘
        ((↑) : ℂ → ℂ ⧸ rectangularLattice p q) =
      Prod.map ((↑) : ℝ → AddCircle p) ((↑) : ℝ → AddCircle q) ∘ Complex.equivRealProdCLM :=
  funext fun z ↦ rectangularLatticeQuotientAddEquiv_mk p q z

/-- Along the covering maps `ℝ × ℝ → ℝ / pℤ × ℝ / qℤ` and `ℂ → ℂ ⧸ (pℤ + qiℤ)`, the inverse of
`TauCeti.rectangularLatticeQuotientAddEquiv` is the identification `(a, b) ↦ a + b i` of
`ℝ × ℝ` with `ℂ`. -/
theorem rectangularLatticeQuotientAddEquiv_symm_comp_prodMap :
    (rectangularLatticeQuotientAddEquiv p q).symm ∘
        Prod.map ((↑) : ℝ → AddCircle p) ((↑) : ℝ → AddCircle q) =
      ((↑) : ℂ → ℂ ⧸ rectangularLattice p q) ∘ Complex.equivRealProdCLM.symm :=
  funext fun z ↦ rectangularLatticeQuotientAddEquiv_symm_mk p q z.1 z.2

/-- The isomorphism `ℂ ⧸ (pℤ + qiℤ) ≃ ℝ / pℤ × ℝ / qℤ`, `[z] ↦ ([Re z], [Im z])`, as a `C^n`
diffeomorphism, for the quotient manifold structure of `ℂ ⧸ (pℤ + qiℤ)`, modelled on `ℂ` as a real
space, and the product of the circle manifolds. It is analytic for `n = ω`. -/
def rectangularLatticeQuotientDiffeomorph (n : ℕ∞ω) :
    Diffeomorph 𝓘(ℝ, ℂ) (𝓘(ℝ).prod 𝓘(ℝ)) (ℂ ⧸ rectangularLattice p q)
      (AddCircle p × AddCircle q) n where
  toEquiv := (rectangularLatticeQuotientAddEquiv p q).toEquiv
  contMDiff_toFun := by
    -- Read along the covering map of `ℂ ⧸ Λ`, the map is the composite of `z ↦ (Re z, Im z)` with
    -- the covering map of the torus.
    rw [AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv,
      ← ((rectangularLattice p q).isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, ℂ)) (n := n)
        ).contMDiff_comp_iff QuotientAddGroup.mk_surjective le_rfl,
      rectangularLatticeQuotientAddEquiv_comp_mk]
    exact (AddCircle.isLocalDiffeomorph_prodMap_coe p q n).contMDiff.comp
      Complex.equivRealProdCLM.contDiff.contMDiff
  contMDiff_invFun := by
    rw [AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv_symm,
      ← (AddCircle.isLocalDiffeomorph_prodMap_coe p q n).contMDiff_comp_iff
        (AddCircle.prodMap_coe_surjective p q) le_rfl,
      rectangularLatticeQuotientAddEquiv_symm_comp_prodMap]
    exact ((rectangularLattice p q).isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, ℂ)) (n := n)
      ).contMDiff.comp
      Complex.equivRealProdCLM.symm.contDiff.contMDiff

@[simp]
theorem coe_rectangularLatticeQuotientDiffeomorph (n : ℕ∞ω) :
    ⇑(rectangularLatticeQuotientDiffeomorph p q n) = rectangularLatticeQuotientAddEquiv p q :=
  (rfl)

@[simp]
theorem coe_rectangularLatticeQuotientDiffeomorph_symm (n : ℕ∞ω) :
    ⇑(rectangularLatticeQuotientDiffeomorph p q n).symm =
      (rectangularLatticeQuotientAddEquiv p q).symm :=
  (rfl)

/-- **The derivative of `ℂ ⧸ (pℤ + qiℤ) ≃ ℝ / pℤ × ℝ / qℤ`.** Read in the charts of the quotient
and of the product of circles, whose tangent spaces are `ℂ` and `ℝ × ℝ`, the isomorphism
`[z] ↦ ([Re z], [Im z])` has derivative the identification `z ↦ (Re z, Im z)` at every point. -/
theorem hasMFDerivAt_rectangularLatticeQuotientAddEquiv (z : ℂ) :
    HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ).prod 𝓘(ℝ)) (rectangularLatticeQuotientAddEquiv p q)
      (z : ℂ ⧸ rectangularLattice p q) (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) := by
  have hΦ := ((rectangularLatticeQuotientDiffeomorph p q 1).mdifferentiable one_ne_zero
    (z : ℂ ⧸ rectangularLattice p q)).hasMFDerivAt
  rw [coe_rectangularLatticeQuotientDiffeomorph] at hΦ
  -- Along the covering map `ℂ → ℂ ⧸ Λ`, whose derivative is the identity, the isomorphism is the
  -- composite of `z ↦ (Re z, Im z)` with the covering map of the torus, whose derivative is the
  -- identity as well.
  have h₁ := hΦ.comp z ((rectangularLattice p q).hasMFDerivAt_quotientMk (𝕜 := ℝ) z)
  rw [rectangularLatticeQuotientAddEquiv_comp_mk] at h₁
  have h₂ := (AddCircle.hasMFDerivAt_prodMap_coe p q (Complex.equivRealProdCLM z)).comp z
    (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).hasMFDerivAt
  have hd : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ).prod 𝓘(ℝ)) (rectangularLatticeQuotientAddEquiv p q)
      (z : ℂ ⧸ rectangularLattice p q) = (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) := by
    ext v
    exact congr($(h₁.mfderiv.symm.trans h₂.mfderiv) v)
  rwa [hd] at hΦ

/-- The isomorphism `ℂ ⧸ (pℤ + qiℤ) ≃ ℝ / pℤ × ℝ / qℤ` is continuous. -/
@[fun_prop]
theorem continuous_rectangularLatticeQuotientAddEquiv :
    Continuous (rectangularLatticeQuotientAddEquiv p q) := by
  rw [← coe_rectangularLatticeQuotientDiffeomorph p q 0]
  exact Diffeomorph.continuous _

/-- The differential of `ℂ ⧸ (pℤ + qiℤ) ≃ ℝ / pℤ × ℝ / qℤ` at every point is the real-linear
identification `z ↦ (Re z, Im z)` of the model `ℂ` with `ℝ × ℝ`, the tangent spaces of both sides
being read in their quotient charts. -/
@[simp]
theorem mfderiv_rectangularLatticeQuotientAddEquiv (z : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ).prod 𝓘(ℝ)) (rectangularLatticeQuotientAddEquiv p q)
        (z : ℂ ⧸ rectangularLattice p q) =
      (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) :=
  (hasMFDerivAt_rectangularLatticeQuotientAddEquiv p q z).mfderiv

end TauCeti
