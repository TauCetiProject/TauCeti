/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Killing.Basic
public import TauCeti.Algebra.Lie.Oper.Miura.Basic
public import TauCeti.LinearAlgebra.RootSystem.CoweightLattice.Basis
public import TauCeti.RingTheory.DifferentialPolynomial.Screening
import TauCeti.Algebra.Lie.Oper.Miura.Regular
import TauCeti.RingTheory.DifferentialPolynomial.Taylor

/-!
# The Miura transformation on differential polynomials

Let `(h, e, f)` be an `sl₂` triple in a finite-dimensional Lie algebra `𝔤` over a field `K` of
characteristic zero, and let `𝔤₀` be the centralizer of `h`. Let `p` be a basis of `ker (ad e)`
indexed by `ν`, and let `a` be a finite family in `𝔤₀` indexed by `μ`. The coordinates `q j` of the
Miura transform of `∑ i, y i ⊗ a i` in the basis `p` are differential polynomials in the `y i`.
Substitution of these polynomials is the **Miura pullback**, a homomorphism of differential algebras

`K[q j, q j', q j'', …] → K[y i, y i', y i'', …]`

(`IsSl2Triple.miuraPullback`, `IsSl2Triple.lift_miuraPullback`). A family of power series over a
commutative `K`-algebra `R` is the same as an `R`-valued point of the algebra of differential
polynomials, by its Taylor coefficients. So for a principal triple and a basis `a` of the Cartan
subalgebra, the algebras are those of the functions on opers on the formal disc and on their generic
Miura structures.

**The Miura pullback is injective** if the family `a` spans `𝔤₀` and `1` is not an eigenvalue of
`ad h` (`IsSl2Triple.miuraPullback_injective`), in particular in the principal case. This follows
from the surjectivity of the regular Miura transformation over every `K`-algebra: over the algebra
of differential polynomials in the `q j`, the family of the Taylor expansions of the `q j` is the
Miura transform of some family `y`, and evaluation at `y` followed by `X = 0` is a left inverse.

**The image is killed by the screening derivations.** For a principal triple let `y i = -α_i(u)`,
where the `α_i` are the simple roots and `u` is the generic element of the Cartan subalgebra. This
is the choice of `a` as the negatives of the fundamental coweights. Then the Miura pullback takes
values in the kernels of the screening derivations of the Cartan matrix
(`IsSl2Triple.range_miuraPullback_le`). The image is in fact the intersection of these kernels:
this is `IsSl2Triple.range_miuraPullback` in `TauCeti.Algebra.Lie.Oper.Miura.ScreeningKernel`. The
minus sign comes from the convention for these derivations, which describe the infinitesimal changes
`y j ↦ y j + A j i • s` for the solutions `s` of `s' = y i s` with `s ^ 2 = 0`, while the
infinitesimal gauge transformation along `α_i` is given by a solution of `s' = -α_i(u) s` with
`s ^ 2 = 0`.

## Main definitions

* `IsSl2Triple.miuraPullback`: the Miura pullback.

## Main results

* `IsSl2Triple.miuraPullback_def`: the Miura pullback as a lift of its values on the
  indeterminates.
* `IsSl2Triple.lift_miuraPullback`: the values of the Miura pullback of a differential polynomial.
* `IsSl2Triple.exists_normalFormCoordinates_sliceConnection_eq`: the regular Miura transformation
  is surjective, in coordinates.
* `IsSl2Triple.miuraPullback_injective` and `IsSl2Triple.miuraPullback_coe_injective`: the Miura
  pullback is injective.
* `IsSl2Triple.range_miuraPullback_le`: the Miura pullback takes values in the intersection of the
  kernels of the screening derivations.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. **103** (2007),
  §8.2.1 and §8.2.3.
-/

public section

open LieAlgebra TauCeti
open scoped TensorProduct PowerSeries

namespace IsSl2Triple

section General

variable {K 𝔤 μ ν : Type*} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  [FiniteDimensional K 𝔤] {h e f : 𝔤} (t : IsSl2Triple h e f) [Fintype μ] [Fintype ν]
  (p : Module.Basis ν K (ad K 𝔤 e).ker) (a : μ → 𝔤)

open DifferentialPolynomial

/-- **The Miura pullback.** For a basis `p` of `ker (ad e)` and a finite family `a` in `𝔤`, this
homomorphism of differential algebras sends the indeterminate `q j` to the `j`-th coordinate of the
normal form of the connection `δ + f + ∑ i, y i ⊗ a i`, where the `y i` are the indeterminates of
the target. The value is `0` by convention if this connection has no normal form, that is, if the
`a i` do not all have nonnegative weight. -/
noncomputable def miuraPullback : DifferentialPolynomial K ν →ₐ[K] DifferentialPolynomial K μ :=
  lift (deriv K μ) (t.normalFormCoordinates (deriv K μ) p
    (sliceConnection f a fun i ↦ MvPolynomial.X (i, 0)))

/-- The Miura pullback is the homomorphism of differential algebras with the given values on the
indeterminates. -/
theorem miuraPullback_def : t.miuraPullback p a =
    lift (deriv K μ) (t.normalFormCoordinates (deriv K μ) p
      (sliceConnection f a fun i ↦ MvPolynomial.X (i, 0))) :=
  (rfl)

/-- The Miura pullback sends the `n`-th derivative of an indeterminate to the `n`-th derivative of
the corresponding coordinate of the normal form. -/
@[simp]
theorem miuraPullback_X (j : ν × ℕ) : t.miuraPullback p a (MvPolynomial.X j) =
    (deriv K μ)^[j.2] (t.normalFormCoordinates (deriv K μ) p
      (sliceConnection f a fun i ↦ MvPolynomial.X (i, 0)) j.1) := by
  rw [miuraPullback_def, lift_X]

/-- The Miura pullback commutes with the translations. -/
@[simp]
theorem miuraPullback_deriv (P : DifferentialPolynomial K ν) :
    t.miuraPullback p a (deriv K ν P) = deriv K μ (t.miuraPullback p a P) := by
  rw [miuraPullback_def, lift_deriv]

variable {a} {B : Type*} [CommRing B] [Algebra K B] (δ : Derivation K B B)

/-- **The values of the Miura pullback.** Let the `a i` have nonnegative weight. In every
differential algebra `(B, δ)`, the value of the Miura pullback of `P` at a family `y` is the value
of `P` at the coordinates of the normal form of the connection `δ + f + ∑ i, y i ⊗ a i`. -/
theorem lift_miuraPullback (ha : ∀ i, a i ∈ (LieFiltration.ofEigenspaceAd K h).layer 0)
    (y : μ → B) (P : DifferentialPolynomial K ν) :
    lift δ y (t.miuraPullback p a P) =
      lift δ (t.normalFormCoordinates δ p (sliceConnection f a y)) P := by
  rw [miuraPullback_def, map_lift _ (lift δ y) (lift_deriv δ y)]
  congr 2
  rw [← t.normalFormCoordinates_map p (lift δ y) (fun b ↦ (lift_deriv δ y b).symm)
    (sliceConnection_sub_mem_baseChange f ha _), map_sliceConnection]
  simp

/-- **The regular Miura transformation is surjective, in coordinates.** Let `1` not be an eigenvalue
of `ad h` and let the span of the `a i` contain the centralizer of `h`. Then every family `q` of
power series consists of the coordinates of the normal form of `d/dX + f + ∑ i, y i ⊗ a i` for some
family `y`. -/
theorem exists_normalFormCoordinates_sliceConnection_eq (h1 : (ad K 𝔤 h).eigenspace 1 = ⊥)
    (ha : (ad K 𝔤 h).eigenspace 0 ≤ Submodule.span K (Set.range a)) {R : Type*} [CommRing R]
    [Algebra K R] (q : ν → R⟦X⟧) :
    ∃ y : μ → R⟦X⟧, t.normalFormCoordinates (PowerSeries.derivative.restrictScalars K) p
      (sliceConnection f a y) = q := by
  obtain ⟨u, hu, huq⟩ := t.exists_miura_eq h1 (q := ∑ j, q j ⊗ₜ[K] (p j : 𝔤))
    (sum_mem fun j _ ↦ Submodule.tmul_mem_baseChange_of_mem _ (p j).property)
  replace hu := Submodule.baseChange_mono _ ha hu
  rw [Submodule.baseChange_span, ← Set.range_comp, Submodule.mem_span_range_iff_exists_fun]
    at hu
  obtain ⟨y, rfl⟩ := hu
  refine ⟨y, t.normalFormCoordinates_eq _ p ?_⟩
  rw [sliceConnection_def _ _ q, ← huq, t.one_tmul_f_add_miura, sliceConnection_def]
  simp [TensorProduct.smul_tmul']

/-- **The Miura pullback is injective** if `1` is not an eigenvalue of `ad h` and the family `a`
has nonnegative weight and its span contains the centralizer of `h`. The `a i` need not be linearly
independent. -/
theorem miuraPullback_injective (h1 : (ad K 𝔤 h).eigenspace 1 = ⊥)
    (ha0 : ∀ i, a i ∈ (LieFiltration.ofEigenspaceAd K h).layer 0)
    (ha : (ad K 𝔤 h).eigenspace 0 ≤ Submodule.span K (Set.range a)) :
    Function.Injective (t.miuraPullback p a) := by
  -- The family of Taylor expansions of the indeterminates is a Miura transform.
  obtain ⟨y, hy⟩ := t.exists_normalFormCoordinates_sliceConnection_eq p h1 ha
    fun j ↦ (deriv K ν).formalTaylor (MvPolynomial.X (j, 0))
  -- Evaluation at `y`, followed by the constant coefficient, is a left inverse.
  refine Function.LeftInverse.injective (g := fun P ↦ PowerSeries.constantCoeff
    (lift (PowerSeries.derivative.restrictScalars K) y P)) fun P ↦ ?_
  beta_reduce
  rw [t.lift_miuraPullback p _ ha0, hy, lift_formalTaylor, Derivation.constantCoeff_formalTaylor]

end General

section Principal

open LieAlgebra.IsKilling DifferentialPolynomial

-- A Lie algebra with nondegenerate Killing form is finite-dimensional.
attribute [local instance] TauCeti.finite_of_isKilling

variable {K 𝔤 μ ν : Type*} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  [IsKilling K 𝔤] {H : LieSubalgebra K 𝔤} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H 𝔤] {b : (rootSystem H).Base} {e f : 𝔤}
  (t : IsSl2Triple ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤) e f)
  [Fintype μ] [Fintype ν] (p : Module.Basis ν K (ad K 𝔤 e).ker)

omit [Fintype μ] in
private theorem coe_mem_layer_zero (a : μ → H) (i : μ) :
    (a i : 𝔤) ∈ (LieFiltration.ofEigenspaceAd K
      ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)).layer 0 :=
  LieFiltration.eigenspace_ad_zero_le_ofEigenspaceAd_layer_zero _
    (b.eigenspace_ad_twoWeylVector_flip_zero ▸ SetLike.coe_mem _)

/-- **The Miura pullback is injective** for a principal triple `(2ρ^∨, e, f)` and a family `a` that
spans the Cartan subalgebra. -/
theorem miuraPullback_coe_injective {a : μ → H} (ha : Submodule.span K (Set.range a) = ⊤) :
    Function.Injective (t.miuraPullback p fun i ↦ (a i : 𝔤)) := by
  have h := congrArg (Submodule.map H.toSubmodule.subtype) ha
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at h
  exact t.miuraPullback_injective p b.eigenspace_ad_twoWeylVector_flip_one_eq_bot
    (coe_mem_layer_zero a) (b.eigenspace_ad_twoWeylVector_flip_zero.trans h.symm).le

/-- **The Miura pullback and the screening derivations.** Let `(2ρ^∨, e, f)` be a principal triple
and let `y j = -α_j(u)` be the coordinates of the generic element `u` of the Cartan subalgebra. The
screening derivation of the Cartan matrix attached to a simple root `α_i` kills the Miura pullback
of every differential polynomial. -/
theorem miuraPullback_mem_kerSubalgebra_screening (i : b.support) (P : DifferentialPolynomial K ν) :
    t.miuraPullback p (fun j ↦ ((-b.fundamentalCoweightBasis j : H) : 𝔤)) P ∈
      (screening (b.cartanMatrix.map ((↑) : ℤ → K)) i).kerSubalgebra := by
  rw [Derivation.mem_kerSubalgebra, screening_eq_zero_iff]
  intro B _ _ D y s hs hs2
  let : CommRing B := (algebraMap K B).commSemiringToCommRing
  have ha := coe_mem_layer_zero (b := b) fun j ↦ -b.fundamentalCoweightBasis j
  rw [t.lift_miuraPullback p D ha, t.lift_miuraPullback p D ha]
  let u : B ⊗[K] H := ∑ j, y j ⊗ₜ[K] (-b.fundamentalCoweightBasis j)
  have hu : ((rootSystem H).root i).baseChange B u = -y i := by
    classical
    have h (j : b.support) : (rootSystem H).root i (b.fundamentalCoweightBasis j) =
        if i = j then 1 else 0 := by
      simpa only [RootPairing.root', rootSystem_toLinearMap_apply] using
        b.root'_fundamentalCoweightBasis i j
    simp only [u, map_sum, Module.Dual.baseChange_apply_tmul, map_neg, h]
    simp
  have hmiura := t.miura_add_smul_one_tmul_coroot D i u (s := -s)
    (by rw [hu, map_neg, hs]; linear_combination hs2)
  have hy : H.toSubmodule.subtype.baseChange B u =
      ∑ j, y j ⊗ₜ[K] ((-b.fundamentalCoweightBasis j : H) : 𝔤) := by
    simp [u]
  have hys : H.toSubmodule.subtype.baseChange B u +
      (-s) • 1 ⊗ₜ (((rootSystem H).coroot i : H) : 𝔤) =
        ∑ j, (y j + (b.cartanMatrix.map ((↑) : ℤ → K)) j i • s) ⊗ₜ[K]
          ((-b.fundamentalCoweightBasis j : H) : 𝔤) := by
    rw [hy, b.coroot_eq_sum_cartanMatrix_smul_fundamentalCoweightBasis i]
    simp only [TensorProduct.add_tmul, Finset.sum_add_distrib, AddSubmonoidClass.coe_finsetSum,
      TensorProduct.tmul_sum, Finset.smul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, H.coe_smul, H.coe_neg, Matrix.map_apply,
      TensorProduct.neg_tmul, TensorProduct.tmul_neg, TensorProduct.smul_tmul]
  rw [hys, hy] at hmiura
  congr 2
  refine t.normalFormCoordinates_eq D p ?_
  rw [t.sliceConnection_normalFormCoordinates D p (sliceConnection_sub_mem_baseChange f ha _),
    sliceConnection_def, sliceConnection_def, ← t.one_tmul_f_add_miura, ← t.one_tmul_f_add_miura,
    hmiura]

/-- **The image of the Miura pullback** lies in the intersection of the kernels of the screening
derivations of the simple roots, for a principal triple and the coordinates `y j = -α_j(u)` of the
generic element `u` of the Cartan subalgebra. -/
theorem range_miuraPullback_le :
    (t.miuraPullback p fun j ↦ ((-b.fundamentalCoweightBasis j : H) : 𝔤)).range ≤
      ⨅ i, (screening (b.cartanMatrix.map ((↑) : ℤ → K)) i).kerSubalgebra := by
  rintro _ ⟨P, rfl⟩
  exact Algebra.mem_iInf.2 fun i ↦ t.miuraPullback_mem_kerSubalgebra_screening p i P

end Principal

end IsSl2Triple
