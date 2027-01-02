/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.RepresentationTheory.HeckeAlgebra.Satake.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.IwasawaBruhat

/-!
# The Satake transform for the general linear group

Let `𝒪` be a valuation subring of a field `K`, with value group `Γ`. The Iwasawa decomposition says
that `GL_m(K) = B GL_m(𝒪)` for the subgroup `B` of upper triangular matrices. The valuations of the
diagonal entries define a homomorphism `B →* Γ^m`, which is trivial on `B ∩ GL_m(𝒪)` and whose
kernel is `U (B ∩ GL_m(𝒪))` for the subgroup `U` of upper unitriangular matrices. We obtain the
Satake transform

`HeckeRing.GLn.satakeTransform 𝒪 ξ : 𝓗(GL_m(K), GL_m(𝒪); A) →ₐ[A] A[Γ^m]`

for every character `ξ : Γ^m →* A`, the weight. Its coefficient at the valuations of `t` is
`ξ(|t|) ∑_{n ∈ U / (U ∩ GL_m(𝒪))} f(diag(t) n)`. The weight `ξ = 1` gives the raw transform.

## Main definitions

* `TauCeti.UpperTriangularGroup.diagValuation`: the valuations of the diagonal entries.
* `HeckeRing.GLn.satakeTransform`: the Satake transform of weight `ξ`.

## Main results

* `TauCeti.exists_mem_upperTriangularGroup_mul_mem_integralGL`: `GL_m(K) = B GL_m(𝒪)`.
* `TauCeti.UpperTriangularGroup.diagValuation_eq_one_iff`: the kernel of the valuations of the
  diagonal entries.
* `HeckeRing.GLn.coindHeckeCharacter_mapRingHom_algebraMap`: the Hecke eigenvalue on the spherical
  line of an unramified principal series is a value of the Satake transform.
* `HeckeRing.GLn.coeff_satakeTransform`: the coefficients of the Satake transform.

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over `p`-adic fields*,
  Publ. Math. IHÉS 18 (1963), 5–69.
-/

public section

noncomputable section

open Matrix HeckeRing.GLn Subgroup.HeckeFunctionAlgebra
open scoped MonoidAlgebra Pointwise

namespace TauCeti

variable {m K : Type*} [Fintype m] [LinearOrder m] [Field K] (O : ValuationSubring K)

/-- **The Iwasawa decomposition** `GL_m(K) = B GL_m(𝒪)`, for `B` the upper triangular subgroup and
`𝒪` a valuation subring of `K`. -/
theorem exists_mem_upperTriangularGroup_mul_mem_integralGL (g : GL m K) :
    ∃ b ∈ upperTriangularGroup m K, ∃ k ∈ integralGL O K m, g = b * k := by
  obtain ⟨u, hu, t, σ, k, hk, rfl⟩ := exists_eq_mul_diagGL_mul_permutationGL_mul O g
  refine ⟨u * GeneralLinearGroup.diagonal t, mul_mem
    (UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup hu)
    (diagGL_mem_upperTriangularGroup t), permutationGL σ * k,
    mul_mem ⟨permutationGL σ, map_permutationGL _ _⟩ (Subgroup.map_le_range _ _ hk), ?_⟩
  rw [mul_assoc _ _ k]

namespace UpperTriangularGroup

variable (m) in
/-- The valuations of the diagonal entries of an invertible upper triangular matrix. -/
def diagValuation : upperTriangularGroup m K →* (m → O.ValueGroupˣ) :=
  ((Units.map (O.valuation : K →* O.ValueGroup)).compLeft m).comp diag

@[simp]
theorem diagValuation_apply (b : upperTriangularGroup m K) (i : m) :
    diagValuation m O b i = Units.map (O.valuation : K →* O.ValueGroup) (diag b i) :=
  (rfl)

/-- The diagonal entries of an integral invertible upper triangular matrix are units of `𝒪`. -/
theorem diagValuation_eq_one_of_mem_integralGL (b : upperTriangularGroup m K)
    (hb : (b : GL m K) ∈ integralGL O K m) : diagValuation m O b = 1 := by
  have hle (c : upperTriangularGroup m K) (hc : (c : GL m K) ∈ integralGL O K m) (i : m) :
      diagValuation m O c i ≤ 1 := by
    obtain ⟨k, hk⟩ := hc
    rw [← Units.val_le_val, diagValuation_apply, Units.coe_map, Units.val_one,
      MonoidHom.coe_ofClass, diag_apply_val, ← hk]
    exact (O.valuation_le_one_iff _).2 (k.val i i).property
  funext i
  refine le_antisymm (hle b hb i) ?_
  have h := hle b⁻¹ (inv_mem hb) i
  rwa [map_inv, Pi.inv_apply, inv_le_one] at h

/-- The diagonal entries of an invertible upper triangular matrix all have valuation one exactly
when the matrix is the product of an upper unitriangular matrix and an integral one. -/
theorem diagValuation_eq_one_iff {b : upperTriangularGroup m K} :
    diagValuation m O b = 1 ↔
      ∃ n ∈ upperUnitriangularGroup m K, ∃ k ∈ integralGL O K m, (b : GL m K) = n * k := by
  constructor
  · intro h
    refine ⟨_, (mul_inv_diagGL_mem_upperUnitriangularGroup_iff b _).2 rfl,
      GeneralLinearGroup.diagonal (diag b), ?_, by rw [inv_mul_cancel_right]⟩
    have hu (i : m) : diag b i ∈ O.unitGroup :=
      (O.mem_unitGroup_iff _).2 (congrArg Units.val (congrFun h i))
    refine ⟨GeneralLinearGroup.diagonal fun i ↦ O.unitGroupMulEquiv ⟨_, hu i⟩, ?_⟩
    ext i j
    by_cases hij : i = j <;> simp [hij]
  · rintro ⟨n, hn, k, hk, h⟩
    let n' : upperTriangularGroup m K := ⟨n, upperUnitriangularGroup_le_upperTriangularGroup hn⟩
    have hn' : diagValuation m O n' = 1 := by
      funext i
      rw [diagValuation_apply, diag_eq_one_iff.2 hn, Pi.one_apply, map_one, Pi.one_apply]
    have hk' : ((n'⁻¹ * b : upperTriangularGroup m K) : GL m K) = k := by
      simp [n', h]
    rw [← mul_inv_cancel_left n' b, map_mul, hn', one_mul]
    exact diagValuation_eq_one_of_mem_integralGL O _ (hk' ▸ hk)

end UpperTriangularGroup

end TauCeti

namespace HeckeRing.GLn

open TauCeti UpperTriangularGroup

variable {m K A : Type*} [Fintype m] [LinearOrder m] [Field K] [CommSemiring A]
  (O : ValuationSubring K) (ξ : (m → O.ValueGroupˣ) →* A)

/-- The **Satake transform** for `GL_m(K)` and `GL_m(𝒪)`, of weight `ξ`: the homomorphism sending
`f` to `∑_{b ∈ B / (B ∩ GL_m(𝒪))} f(b) ξ(|b|) [|b|]`, where `|b|` is the family of the valuations of
the diagonal entries of the upper triangular matrix `b`. -/
def satakeTransform :
    (integralGL O K m).HeckeFunctionAlgebra A →ₐ[A] A[m → O.ValueGroupˣ] :=
  Subgroup.HeckeFunctionAlgebra.satakeTransform
    (exists_mem_upperTriangularGroup_mul_mem_integralGL O) (diagValuation m O)
    (diagValuation_eq_one_of_mem_integralGL O) (ξ.comp (diagValuation m O))
    fun b hb ↦ by rw [MonoidHom.comp_apply, diagValuation_eq_one_of_mem_integralGL O b hb, map_one]

/-- The Satake transform for `GL_m(K)` is the Satake transform along the valuations of the diagonal
entries. -/
theorem satakeTransform_def :
    satakeTransform O ξ = Subgroup.HeckeFunctionAlgebra.satakeTransform
      (exists_mem_upperTriangularGroup_mul_mem_integralGL O) (diagValuation m O)
      (diagValuation_eq_one_of_mem_integralGL O) (ξ.comp (diagValuation m O))
      fun b hb ↦ by
        rw [MonoidHom.comp_apply, diagValuation_eq_one_of_mem_integralGL O b hb, map_one] :=
  (rfl)

/-- **The Hecke eigenvalue of an unramified principal series of `GL_m(K)`.** Let `R` be a
commutative `A`-algebra and suppose the upper triangular group acts through `σ` on `R` by
`b ↦ ξ(|b|) t(|b|)`. Then a Hecke function `f` with values in `A` acts on the spherical line of the
representation coinduced from `σ` by the value at `t` of its Satake transform of weight `ξ`. -/
theorem coindHeckeCharacter_mapRingHom_algebraMap {R : Type*} [CommSemiring R] [Algebra A R]
    (σ : Representation R (upperTriangularGroup m K) R)
    (hσ : ∀ b : upperTriangularGroup m K, (b : GL m K) ∈ integralGL O K m → σ b = 1)
    (t : (m → O.ValueGroupˣ) →* R)
    (hσt : ∀ b, σ b 1 = ξ (diagValuation m O b) • t (diagValuation m O b))
    (f : (integralGL O K m).HeckeFunctionAlgebra A) :
    σ.coindHeckeCharacter (exists_mem_upperTriangularGroup_mul_mem_integralGL O) hσ
        (mapRingHom (integralGL O K m) (algebraMap A R) f) =
      MonoidAlgebra.lift A R _ t (satakeTransform O ξ f) :=
  σ.coindHeckeCharacter_mapRingHom_algebraMap _ hσ _ _ _ _ t hσt f

/-- The coefficient of the Satake transform of `f` at the valuations of `b` is the weight times the
sum of `f (b n)` over the cosets of the integral matrices in the upper unitriangular group. Taking
`b` diagonal gives every coefficient. -/
theorem coeff_satakeTransform (f : (integralGL O K m).HeckeFunctionAlgebra A)
    (b : upperTriangularGroup m K) :
    (satakeTransform O ξ f).coeff (diagValuation m O b) =
      ξ (diagValuation m O b) *
        ∑ᶠ n : upperUnitriangularGroup m K ⧸
          (integralGL O K m).subgroupOf (upperUnitriangularGroup m K),
          f (b * (n.out : upperUnitriangularGroup m K)) := by
  have h (n : upperUnitriangularGroup m K) :
      diagValuation m O (Subgroup.inclusion upperUnitriangularGroup_le_upperTriangularGroup n) =
        1 :=
    (diagValuation_eq_one_iff O).2 ⟨n, n.property, 1, one_mem _, (mul_one _).symm⟩
  exact Subgroup.HeckeFunctionAlgebra.coeff_satakeTransform _ _ _ _ _
    upperUnitriangularGroup_le_upperTriangularGroup h
    (fun n ↦ by rw [MonoidHom.comp_apply, h, map_one])
    (fun b hb ↦ (diagValuation_eq_one_iff O).1 hb) f b

/-- Multiplying the weight by `ξ'` multiplies the coefficient of the Satake transform at `l` by
`ξ' l`. For `ξ = 1` this expresses the transform of weight `ξ'` through the raw transform. -/
theorem coeff_satakeTransform_mul (ξ' : (m → O.ValueGroupˣ) →* A)
    (f : (integralGL O K m).HeckeFunctionAlgebra A) (l : m → O.ValueGroupˣ) :
    (satakeTransform O (ξ * ξ') f).coeff l = ξ' l * (satakeTransform O ξ f).coeff l := by
  simp only [satakeTransform, MonoidHom.mul_comp]
  exact Subgroup.HeckeFunctionAlgebra.coeff_satakeTransform_mul_comp _ _
    (diagValuation_eq_one_of_mem_integralGL O) _ _ ξ' f l

/-- The Satake transform for `GL_m(K)` of the indicator of `GL_m(𝒪) g GL_m(𝒪)`, when the left cosets
of `GL_m(𝒪)` in it are represented by upper triangular matrices `b i`. -/
theorem satakeTransform_indicatorDoubleCoset {g : GL m K}
    [(ConjAct.toConjAct g • integralGL O K m).IsFiniteRelIndex (integralGL O K m)]
    {ι : Type*} [Fintype ι] {b : ι → upperTriangularGroup m K}
    (hb : (integralGL O K m).IsCosetSystem (integralGL O K m) g fun i ↦ (b i : GL m K)) :
    satakeTransform O ξ (indicatorDoubleCoset (integralGL O K m) A g) =
      ∑ i, MonoidAlgebra.single (diagValuation m O (b i)) (ξ (diagValuation m O (b i))) :=
  Subgroup.HeckeFunctionAlgebra.satakeTransform_indicatorDoubleCoset _ _ _ _ _ hb

end HeckeRing.GLn
