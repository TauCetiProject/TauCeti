/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Protected.Duality
import TauCeti.Algebra.CharP.LinearMaps
import TauCeti.NumberTheory.LocalField.RootsOfUnity.Torsion
import TauCeti.RepresentationTheory.OfGL.SpecialLinear

/-!
# Coordinates on the first cohomology at a protected place with scalar Frobenius

Let `K` be a finite extension of `ℚ_ℓ` with residue field of order `q`, let `k` be a finite field
of characteristic `p ≠ ℓ` in which `2 ≠ 0`, and let `ρ : G_K → GL₂(k)` be locally constant and
protected, that is, with nontrivial unipotent inertia image. Suppose that a tame generator `τ` of
inertia acts by `U = [[1, 1], [0, 1]]` and that an arithmetic Frobenius lift `φ` acts by a scalar,
for instance trivially. Then `q = 1` in `k`, so `K` contains the `p`-th roots of unity. Let `M` be a
discrete `G_K`-module identified with the trace-zero adjoint `ad⁰ ρ` by an equivariant additive
isomorphism `ψ`, and write `e = E₁₂` and `f = E₂₁`.

The element `φ` acts trivially on `M`, and the coboundaries evaluated at `τ` are the upper
triangular trace-zero matrices. So the class of a cocycle `c` has two well-defined coordinates, the
lower left entry of `c(τ)` and the upper right entry of `c(φ)` (`TauCeti.unipotentH1Coord`). This
file proves that these coordinates identify `H¹(K, M)` with `k × k`, and that the unramified line
`H¹_ur(K, M)`, which is the tangent line `L_v` of the unipotent-inertia condition
(`MonoidHom.IsProtectedAt.mem_unramifiedH1_iff_firstOrderMatrix_sub_one_sq_eq_zero`), is the line
on which the first coordinate vanishes.

When moreover `6 ≠ 0` in `k`, that is `p ≥ 5`, every cocycle takes at `φ` a value in the line
`k e`, and the class with coordinates `(a, b)` is the class of a cocycle with `c(τ) = a f` and
`c(φ) = b e`. So, as an additive group, `H¹(K, M)` is the direct sum of the classes of the cocycles
with values `(a f, 0)` at `(τ, φ)` and of those with values `(0, b e)`, and the latter form `L_v`.

The relation `φ τ φ⁻¹ = τ ^ q` of the tame quotient gives
`c(φ) + c(τ) = c(τ ^ q) + Ad(U) c(φ)`, and `ρ(τ ^ q) = U ^ q = U`. A cocycle vanishing at `τ`
therefore takes at `φ` a value fixed by `Ad(U)`, which lies in `k e`; if its coordinates vanish it
vanishes at `φ` and `τ`, hence everywhere. So the coordinates are injective, and bijective because
`H¹(K, M)` has `(#k) ^ 2` elements by local duality and Tate's local Euler characteristic formula
(`MonoidHom.IsProtectedAt.natCard_H1_eq_natCard_sq_of_hasEnoughRootsOfUnity`). For `p ≥ 5`,
`c(τ ^ q) = ∑_{i < q} Ad(Uⁱ) c(τ) = c(τ)` since `q ≡ 1 mod p`
(`TauCeti.sum_range_adRepresentation_pow_of_upperRightHom`), so `c(φ)` is fixed by `Ad(U)` for
every cocycle.

## Main definitions

* `TauCeti.unipotentH1Coord`: the coordinates `(c(τ)₁₀, c(φ)₀₁)` of a class of `H¹(K, M)`, for
  `ρ(τ) = U` and `ρ(φ)` central.

## Main results

* `MonoidHom.IsProtectedAt.unipotentH1Coord_bijective`: the coordinates identify `H¹(K, M)` with
  `k × k`.
* `MonoidHom.IsProtectedAt.mem_unramifiedH1_iff_unipotentH1Coord_fst_eq_zero`: the unramified line
  is the line on which the first coordinate vanishes.
* `MonoidHom.IsProtectedAt.exists_coe_apply_eq_upperRight_of_isArithFrobeniusLift_of_six_ne_zero`:
  for `p ≥ 5`, every cocycle takes at `φ` a value `[[0, b], [0, 0]]`.
* `MonoidHom.IsProtectedAt.exists_Z1_coe_apply_eq_lowerLeft_and_coe_apply_eq_upperRight`: for
  `p ≥ 5`, every pair `(a, b)` is realised by a cocycle with `c(τ) = a f` and `c(φ) = b e`.

## References

* CaptainSude (pseudonymous), *Every elliptic curve over a CM number field is modular*,
  GitHub release v1.0.0 (2026), Lemmas 3.1 and 3.2, for `p = 5`, `μ₅ ⊂ K` and `ρ(φ) = 1`.
-/

public section

open Matrix Matrix.GeneralLinearGroup TauCeti TauCeti.ContCohomology TauCeti.TameCohomology
open scoped ValuativeRel nonZeroDivisors

namespace TauCeti

variable {K : Type*} [Field K] {k : Type*} [CommRing k]
  {ρ : Field.absoluteGaloisGroup K →* GL (Fin 2) k} {M : Type*} [AddCommGroup M]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction (AbsoluteGaloisGroup K) M]
  [ContinuousSMul (AbsoluteGaloisGroup K) M] {ψ : M ≃+ LinearMap.ker (traceLinearMap (Fin 2) k k)}

/-- **The coordinates of a class at a transvection and a scalar.** Let `M ≅ ad⁰ ρ` through `ψ`,
and let `ρ(τ) = U = [[1, 1], [0, 1]]` and `ρ(φ)` be central. The class of a cocycle `c` has
coordinates the lower left entry of `c(τ)` and the upper right entry of `c(φ)`: coboundaries
vanish in both, since `Ad(U) - 1` takes values in the upper triangular matrices and `φ` acts
trivially. -/
noncomputable def unipotentH1Coord
    (hψ : ∀ (σ : Field.absoluteGaloisGroup K) (m : M),
      ψ (absoluteGaloisGroupRestrictEquiv K σ • m) = adZeroRepresentation ρ σ (ψ m))
    {τ : Field.absoluteGaloisGroup K} (hρτ : ρ τ = upperRightHom 1)
    {φ : Field.absoluteGaloisGroup K} (hρφ : ρ φ ∈ Subgroup.center (GL (Fin 2) k)) :
    H1 (AbsoluteGaloisGroup K) M →+ k × k :=
  QuotientAddGroup.lift
    ((B1 (AbsoluteGaloisGroup K) M).addSubgroupOf (Z1 (AbsoluteGaloisGroup K) M))
    (AddMonoidHom.mk' (fun c ↦
      ((ψ ((c : AbsoluteGaloisGroup K → M) (absoluteGaloisGroupRestrictEquiv K τ)) :
          Matrix (Fin 2) (Fin 2) k) 1 0,
        (ψ ((c : AbsoluteGaloisGroup K → M) (absoluteGaloisGroupRestrictEquiv K φ)) :
          Matrix (Fin 2) (Fin 2) k) 0 1))
      fun _ _ ↦ by simp) <| by
    rintro ⟨c, hc⟩ hb
    obtain ⟨m, hm⟩ := mem_B1_iff.mp hb
    have hm' (g : AbsoluteGaloisGroup K) : c g = g • m - m := (hm g).symm
    simp [hm', hψ, coe_adZeroRepresentation_apply, adZeroRepresentation_eq_one_of_mem_center ρ hρφ,
      adRepresentation_apply_of_upperRightHom ρ hρτ]

/-- The coordinates of the class of a cocycle `c` are the lower left entry of `c(τ)` and the upper
right entry of `c(φ)`. -/
@[simp]
theorem unipotentH1Coord_mk
    (hψ : ∀ (σ : Field.absoluteGaloisGroup K) (m : M),
      ψ (absoluteGaloisGroupRestrictEquiv K σ • m) = adZeroRepresentation ρ σ (ψ m))
    {τ : Field.absoluteGaloisGroup K} (hρτ : ρ τ = upperRightHom 1)
    {φ : Field.absoluteGaloisGroup K} (hρφ : ρ φ ∈ Subgroup.center (GL (Fin 2) k))
    (c : Z1 (AbsoluteGaloisGroup K) M) :
    unipotentH1Coord hψ hρτ hρφ (c : H1 (AbsoluteGaloisGroup K) M) =
      ((ψ ((c : AbsoluteGaloisGroup K → M) (absoluteGaloisGroupRestrictEquiv K τ)) :
          Matrix (Fin 2) (Fin 2) k) 1 0,
        (ψ ((c : AbsoluteGaloisGroup K → M) (absoluteGaloisGroupRestrictEquiv K φ)) :
          Matrix (Fin 2) (Fin 2) k) 0 1) :=
  QuotientAddGroup.lift_mk _ _ _

end TauCeti

namespace MonoidHom.IsProtectedAt

section Coordinates

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
  {ρ : Field.absoluteGaloisGroup K →* GL (Fin 2) k}
  (h : ρ.IsProtectedAt (inertiaSubgroup K)) (hc : IsLocallyConstant ρ)
  (hp : p.Coprime (ringChar 𝓀[K])) (h2 : (2 : k) ≠ 0)
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
  {ψ : M ≃+ LinearMap.ker (traceLinearMap (Fin 2) k k)}
  (hψ : ∀ (σ : Field.absoluteGaloisGroup K) (m : M),
    ψ (absoluteGaloisGroupRestrictEquiv K σ • m) = adZeroRepresentation ρ σ (ψ m))
  {τ : inertiaSubgroup K}
  (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤)
  (hρτ : ρ τ = upperRightHom 1) {φ : Field.absoluteGaloisGroup K}
  (hφ : IsArithFrobeniusLift K φ) (hρφ : ρ φ ∈ Subgroup.center (GL (Fin 2) k))

include h hc hp hψ hρτ hφ hρφ

omit [ContinuousSMul (AbsoluteGaloisGroup K) M] in
include h2 in
/-- **The Frobenius relation on cocycles.** If the values `Ad(Uⁱ) c(τ)`, `i < q`, sum to `c(τ)`,
as they do when `p ≥ 5` or when `c(τ) = 0`, then `c(φ)` is fixed by `Ad(U)`, so it is
`[[0, b], [0, 0]]` for some `b`. This is the relation `φ τ φ⁻¹ = τ ^ q` evaluated on `c`. -/
private theorem exists_coe_apply_eq_upperRight_of_sum_eq (c : Z1 (AbsoluteGaloisGroup K) M)
    (hsum : (∑ i ∈ Finset.range (Nat.card 𝓀[K]), adZeroRepresentation ρ τ ^ i)
        (ψ ((c : AbsoluteGaloisGroup K → M)
          (absoluteGaloisGroupRestrictEquiv K (τ : Field.absoluteGaloisGroup K)))) =
      ψ ((c : AbsoluteGaloisGroup K → M)
        (absoluteGaloisGroupRestrictEquiv K (τ : Field.absoluteGaloisGroup K)))) :
    ∃ b : k, (ψ ((c : AbsoluteGaloisGroup K → M) (absoluteGaloisGroupRestrictEquiv K φ)) :
      Matrix (Fin 2) (Fin 2) k) = !![0, b; 0, 0] := by
  -- `c`, read through `ψ`, satisfies the cocycle identity for `ad⁰ ρ`.
  have hf (σ σ' : Field.absoluteGaloisGroup K) :
      ψ ((c : AbsoluteGaloisGroup K → M) (absoluteGaloisGroupRestrictEquiv K (σ * σ'))) =
        adZeroRepresentation ρ σ
            (ψ ((c : AbsoluteGaloisGroup K → M) (absoluteGaloisGroupRestrictEquiv K σ'))) +
          ψ ((c : AbsoluteGaloisGroup K → M) (absoluteGaloisGroupRestrictEquiv K σ)) := by
    rw [map_mul, (mem_Z1_iff.1 c.property).2, map_add, hψ]
  have hτq : ρ ((τ : Field.absoluteGaloisGroup K) ^ Nat.card 𝓀[K]) = ρ τ := by
    rw [apply_pow_of_upperRightHom ρ hρτ,
      h.natCast_natCard_residueField_eq_one_of_apply_mem_center hc hp hφ hρφ, one_mul, hρτ]
  -- The relation `φ τ = τ ^ q φ` of the tame quotient, read through `ψ`.
  have hrel := congrArg ψ <|
    apply_absoluteGaloisGroupRestrictEquiv_mul_eq_apply_pow_mul_of_isArithFrobeniusLift
      (fun _ hg ↦ absoluteGaloisGroupRestrictEquiv_smul_eq_self_of_mem_ker hψ
        (h.wildInertiaSubgroup_le_ker hc hp hg))
      (Module.eq_zero_of_nsmul_eq_zero_of_coprime (CharP.cast_eq_zero k p) hp
        (f := ψ.toAddMonoidHom) ψ.injective) c hφ τ.property
  rw [hf, hf, (adZeroRepresentation ρ).apply_pow_of_apply_mul
      (f := fun σ ↦ ψ ((c : AbsoluteGaloisGroup K → M) (absoluteGaloisGroupRestrictEquiv K σ))) hf,
    hsum, adZeroRepresentation_eq_one_of_mem_center ρ hρφ, one_apply_eq_self] at hrel
  refine (adZeroRepresentation_apply_eq_self_iff_of_upperUnipotent ρ
    (u := (τ : Field.absoluteGaloisGroup K) ^ Nat.card 𝓀[K])
    (by rw [hτq, hρτ, upperRightHom_apply]) (mem_nonZeroDivisors_of_ne_zero h2) _).1
    (add_right_cancel ((add_comm _ _).trans hrel)).symm

omit [ContinuousSMul (AbsoluteGaloisGroup K) M] in
/-- **Frobenius values of cocycles for `p ≥ 5`.** Let `ρ` be locally constant and protected over a
field of characteristic `p` prime to the residue characteristic with `6 ≠ 0`, let an inertia
element `τ` act by `U = [[1, 1], [0, 1]]` and an arithmetic Frobenius lift `φ` act by a scalar, and
let `M ≅ ad⁰ ρ`. Every cocycle takes at `φ` a value `[[0, b], [0, 0]]`, that is, in the line
`k e`. -/
theorem exists_coe_apply_eq_upperRight_of_isArithFrobeniusLift_of_six_ne_zero (h6 : (6 : k) ≠ 0)
    (c : Z1 (AbsoluteGaloisGroup K) M) :
    ∃ b : k, (ψ ((c : AbsoluteGaloisGroup K → M) (absoluteGaloisGroupRestrictEquiv K φ)) :
      Matrix (Fin 2) (Fin 2) k) = !![0, b; 0, 0] := by
  have hq : (Nat.card 𝓀[K] : k) = 1 := h.natCast_natCard_residueField_eq_one_of_apply_mem_center
    hc hp hφ hρφ
  have h2 : (2 : k) ≠ 0 := fun h2 ↦ h6 (by rw [show (6 : k) = 2 * 3 by norm_num, h2, zero_mul])
  refine exists_coe_apply_eq_upperRight_of_sum_eq h hc hp h2 hψ hρτ hφ hρφ c <| Subtype.ext ?_
  simp only [LinearMap.sum_apply, Submodule.coe_sum, ← map_pow, coe_adZeroRepresentation_apply]
  rw [sum_range_adRepresentation_pow_of_upperRightHom ρ hρτ (mem_nonZeroDivisors_of_ne_zero h6)
      (by rw [hq, sub_self, mul_zero]), ← Nat.cast_smul_eq_nsmul k, hq, one_smul]

omit hφ in
include h2 hτ in
/-- **The unramified line in coordinates.** For `ρ` locally constant and protected over a field of
characteristic `p` prime to the residue characteristic with `2 ≠ 0`, with `ρ(τ) = U` for a tame
generator `τ` and `ρ(φ)` central, a class of `H¹(K, M)` is unramified exactly when its first
coordinate, the lower left entry of its cocycle at `τ`, vanishes. -/
theorem mem_unramifiedH1_iff_unipotentH1Coord_fst_eq_zero
    (x : H1 (AbsoluteGaloisGroup K) M) :
    x ∈ unramifiedH1 K M ↔ (unipotentH1Coord hψ hρτ hρφ x).1 = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H c =>
    rw [unipotentH1Coord_mk]
    exact TauCeti.mem_unramifiedH1_iff_apply_one_zero_eq_zero hψ
      (h.wildInertiaSubgroup_le_ker hc hp)
      (Module.eq_zero_of_nsmul_eq_zero_of_coprime (CharP.cast_eq_zero k p) hp
        (f := ψ.toAddMonoidHom) ψ.injective) (Ne.isUnit h2) hτ hρτ c

include h2 hτ in
/-- **The coordinates of `H¹` are injective.** Let `ρ` be locally constant and protected over a
field of characteristic `p` prime to the residue characteristic with `2 ≠ 0`, let a tame generator
`τ` act by `U = [[1, 1], [0, 1]]` and an arithmetic Frobenius lift `φ` act by a scalar, and let
`M ≅ ad⁰ ρ`. A class of `H¹(K, M)` is zero if its cocycles have lower left entry `0` at `τ` and
upper right entry `0` at `φ`. -/
theorem unipotentH1Coord_injective :
    Function.Injective (unipotentH1Coord hψ hρτ hρφ) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  -- The class is unramified, so it has a representative vanishing at `τ`.
  have hM := Module.eq_zero_of_nsmul_eq_zero_of_coprime (CharP.cast_eq_zero k p) hp
    (f := ψ.toAddMonoidHom) ψ.injective
  have hP (g : Field.absoluteGaloisGroup K) (hg : g ∈ wildInertiaSubgroup K) :=
    absoluteGaloisGroupRestrictEquiv_smul_eq_self_of_mem_ker hψ
      (h.wildInertiaSubgroup_le_ker hc hp hg)
  have hur := (h.mem_unramifiedH1_iff_unipotentH1Coord_fst_eq_zero hc hp h2 hψ hτ hρτ hρφ
    x).2 (by rw [hx, Prod.fst_zero])
  rw [mem_unramifiedH1_iff_evalCoinvariants_eq_zero hP hM τ hτ,
    H1.evalCoinvariants_eq_zero_iff] at hur
  obtain ⟨z, rfl, hzτ⟩ := hur
  -- Its value at `φ` is `[[0, b], [0, 0]]` with `b` the second coordinate, which is `0`.
  obtain ⟨b, hb⟩ := exists_coe_apply_eq_upperRight_of_sum_eq h hc hp h2 hψ hρτ hφ hρφ z
    (by simp [hzτ])
  have hb0 : b = 0 := by simpa [hb] using congrArg Prod.snd hx
  have hzφ : (z : AbsoluteGaloisGroup K → M) (absoluteGaloisGroupRestrictEquiv K φ) = 0 := by
    rw [← ψ.map_eq_zero_iff, ← Subtype.coe_inj, hb, hb0, Submodule.coe_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hz :=
    eq_zero_of_isArithFrobeniusLift_of_apply_absoluteGaloisGroupRestrictEquiv_tameGenerator_eq_zero
      hP hM z hφ τ hτ hzφ hzτ
  rw [hz, QuotientAddGroup.mk_zero]

end Coordinates

section Counting

-- Local duality and the Euler characteristic formula are available for `K` and `M` in `Type`.
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
  {ρ : Field.absoluteGaloisGroup K →* GL (Fin 2) k}
  (h : ρ.IsProtectedAt (inertiaSubgroup K)) (hc : IsLocallyConstant ρ)
  (hp : p.Coprime (ringChar 𝓀[K])) (h2 : (2 : k) ≠ 0)
  {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
  {ψ : M ≃+ LinearMap.ker (traceLinearMap (Fin 2) k k)}
  (hψ : ∀ (σ : Field.absoluteGaloisGroup K) (m : M),
    ψ (absoluteGaloisGroupRestrictEquiv K σ • m) = adZeroRepresentation ρ σ (ψ m))
  {τ : inertiaSubgroup K}
  (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤)
  (hρτ : ρ τ = upperRightHom 1) {φ : Field.absoluteGaloisGroup K}
  (hφ : IsArithFrobeniusLift K φ) (hρφ : ρ φ ∈ Subgroup.center (GL (Fin 2) k))

include h hc hp hψ hτ hρτ hφ hρφ

include h2 in
/-- **The coordinates of `H¹` at a protected place with scalar Frobenius.** Let `K` be a finite
extension of `ℚ_ℓ`, let `ρ` be locally constant and protected over a finite field of
characteristic `p ≠ ℓ` with `2 ≠ 0`, let a tame generator `τ` act by `U = [[1, 1], [0, 1]]` and an
arithmetic Frobenius lift `φ` act by a scalar, and let `M ≅ ad⁰ ρ`. Then the lower left entry of
the cocycle at `τ` and its upper right entry at `φ` identify `H¹(K, M)` with `k × k`. -/
theorem unipotentH1Coord_bijective (ℓ : ℕ) [Fact ℓ.Prime] [FinitePadicExtension K ℓ]
    [Finite k] : Function.Bijective (unipotentH1Coord hψ hρτ hρφ) := by
  -- `q = 1` in `k`, so `p ∣ q - 1` and `K` contains the `p`-th roots of unity.
  have hq : (Nat.card 𝓀[K] : k) = 1 := h.natCast_natCard_residueField_eq_one_of_apply_mem_center
    hc hp hφ hρφ
  have hdvd : p ∣ Nat.card 𝓀[K] - 1 := (CharP.cast_eq_zero_iff k p _).1 (by
    rw [Nat.cast_sub Nat.card_pos, hq, Nat.cast_one, sub_self])
  have : HasEnoughRootsOfUnity K p := HasEnoughRootsOfUnity.of_dvd K hdvd
  refine (Nat.bijective_iff_injective_and_card _).2
    ⟨h.unipotentH1Coord_injective hc hp h2 hψ hτ hρτ hφ hρφ, ?_⟩
  rw [h.natCard_H1_eq_natCard_sq_of_hasEnoughRootsOfUnity hc hp h2 hψ ℓ, Nat.card_prod, sq]

/-- **Cocycles with prescribed values at a protected place for `p ≥ 5`.** Let `K` be a finite
extension of `ℚ_ℓ`, let `ρ` be locally constant and protected over a finite field of characteristic
`p ≠ ℓ` with `6 ≠ 0`, let a tame generator `τ` act by `U = [[1, 1], [0, 1]]` and an arithmetic
Frobenius lift `φ` act by a scalar, and let `M ≅ ad⁰ ρ`. For all `a` and `b` there is a cocycle with
`c(τ) = a f` and `c(φ) = b e`, where `e = E₁₂` and `f = E₂₁`. Its class has coordinates `(a, b)`, so
by `MonoidHom.IsProtectedAt.unipotentH1Coord_bijective` every class of `H¹(K, M)` is the class of
such a cocycle for exactly one pair `(a, b)`. -/
theorem exists_Z1_coe_apply_eq_lowerLeft_and_coe_apply_eq_upperRight (ℓ : ℕ)
    [Fact ℓ.Prime] [FinitePadicExtension K ℓ] [Finite k] (h6 : (6 : k) ≠ 0) (a b : k) :
    ∃ c : Z1 (AbsoluteGaloisGroup K) M,
      (ψ ((c : AbsoluteGaloisGroup K → M)
          (absoluteGaloisGroupRestrictEquiv K (τ : Field.absoluteGaloisGroup K))) :
        Matrix (Fin 2) (Fin 2) k) = !![0, 0; a, 0] ∧
      (ψ ((c : AbsoluteGaloisGroup K → M) (absoluteGaloisGroupRestrictEquiv K φ)) :
        Matrix (Fin 2) (Fin 2) k) = !![0, b; 0, 0] := by
  have h2 : (2 : k) ≠ 0 := fun h2 ↦ h6 (by rw [show (6 : k) = 2 * 3 by norm_num, h2, zero_mul])
  obtain ⟨x, hx⟩ := (h.unipotentH1Coord_bijective hc hp h2 hψ hτ hρτ hφ hρφ ℓ).2 (a, b)
  induction x using QuotientAddGroup.induction_on with
  | H c =>
  rw [unipotentH1Coord_mk, Prod.mk.injEq] at hx
  -- Subtract the coboundary that removes the upper triangular part of `c(τ)`.
  let F : LinearMap.ker (traceLinearMap (Fin 2) k k) :=
    ⟨!![0, 0; a, 0], by simp [traceLinearMap_apply, trace_fin_two]⟩
  obtain ⟨Y, hY⟩ := (mem_range_adZeroRepresentation_sub_one_iff_of_upperRightHom ρ hρτ
    (Ne.isUnit h2) (ψ ((c : AbsoluteGaloisGroup K → M) (absoluteGaloisGroupRestrictEquiv K τ)) -
      F)).2 (by simp [F, hx.1])
  let m := ψ.symm Y
  let c' : Z1 (AbsoluteGaloisGroup K) M :=
    c - ⟨d0 (AbsoluteGaloisGroup K) M m, B1_le_Z1 _ _ (d0_mem_B1 m)⟩
  have hc' (g : Field.absoluteGaloisGroup K) :
      ψ ((c' : AbsoluteGaloisGroup K → M) (absoluteGaloisGroupRestrictEquiv K g)) =
        ψ ((c : AbsoluteGaloisGroup K → M) (absoluteGaloisGroupRestrictEquiv K g)) -
          (adZeroRepresentation ρ g Y - Y) := by
    simp [c', m, d0_apply, hψ]
  refine ⟨c', ?_, ?_⟩
  · rw [LinearMap.sub_apply, one_apply_eq_self] at hY
    rw [hc', hY, sub_sub_cancel]
  · obtain ⟨b', hb'⟩ := h.exists_coe_apply_eq_upperRight_of_isArithFrobeniusLift_of_six_ne_zero hc
      hp hψ hρτ hφ hρφ h6 c
    rw [hc', adZeroRepresentation_eq_one_of_mem_center ρ hρφ, one_apply_eq_self, sub_self,
      sub_zero, hb', ← hx.2, hb']
    simp

end Counting

end MonoidHom.IsProtectedAt
