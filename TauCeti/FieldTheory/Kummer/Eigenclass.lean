/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Units
public import Mathlib.FieldTheory.Galois.Abelian
public import TauCeti.Algebra.Group.PowerClassGroup.Reduction
public import TauCeti.FieldTheory.GaloisCohomology.EquivariantKummer
public import TauCeti.FieldTheory.Kummer.Degree
public import TauCeti.RepresentationTheory.LinearCharacter.Eigenspace
import TauCeti.FieldTheory.Kummer.Embedding
import TauCeti.NumberTheory.Cyclotomic.Aut

/-!
# Descent of cyclotomic eigenclasses through a Kummer extension

Let `L/F` be an abelian extension containing a primitive `n`-th root of unity `ζ`, let `χ` be the
character by which `Gal(L/F)` acts on `ζ`, and let `E = L(Δ^{1/n})` for a subgroup `Δ` of `Fˣ`,
for instance `Fˣ` itself. If the elements of `Δ` have `n`-th roots in `E`, the kernel of
`Lˣ ⧸ (Lˣ)ⁿ → Eˣ ⧸ (Eˣ)ⁿ` contains their classes, so if a power class of `E` comes from `L`, it does
so in general in many ways. But `Gal(L/F)` acts trivially on this kernel
(`TauCeti.exists_apply_eq_pow_mul_of_kummerField_map_eq_top`).

Suppose that `1` is the only `n`-th root of unity in `F`. Then the differences `χ⁻¹(σ) - 1` generate
the unit ideal of `ℤ/n`, and a power class of `E` which comes from `L` and on which the
automorphisms of `E/F` act by `χ⁻¹` is the image of a unique `χ⁻¹`-eigenclass of `L`. The degree of
`L/F` need not be prime to `n`, so the eigenclass cannot be found by averaging.

## Main results

* `TauCeti.existsUnique_mem_charEigenspace_powerClassMap_eq`: existence and uniqueness of the
  eigenclass.
* `TauCeti.powerClassReduce_mem_charEigenspace`: for `m ∣ n`, reduction modulo `m`-th powers carries
  the `χ`-eigenclasses to eigenclasses for the reduction of `χ` modulo `m`.
* `TauCeti.eq_of_mem_charEigenspace_of_powerClassMap_eq`: for `m ∣ n`, a `χ⁻¹`-eigenclass modulo
  `m`-th powers is determined by its image in the Kummer extension of exponent `n`, which may be
  larger than the one of exponent `m`.

## References

* F. Calegari, S. Garoufalidis and D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  conjecture*, Ann. Sci. Éc. Norm. Supér. 56 (2023); arXiv:1712.04887v3, Lemma 2.3 and
  Proposition 2.5. The explicit formula for the lift replaces the vanishing of a cohomology group.
-/

public section

open Additive Representation

namespace TauCeti

variable {F L E : Type*} [Field F] [Field L] [Field E] [Algebra F L] [Algebra F E] [Algebra L E]
  [IsScalarTower F L E] {n : ℕ} [NeZero n] {ζ : L}

/-- **Reducing the order of an eigenclass.** For `m ∣ n`, if `Gal(L/F)` acts on a class in
`Lˣ ⧸ (Lˣ)ⁿ` through a character `χ` with values in `(ℤ/n)ˣ`, it acts on the reduction of the class
in `Lˣ ⧸ (Lˣ)ᵐ` through the reduction of `χ` modulo `m`. -/
theorem powerClassReduce_mem_charEigenspace {m : ℕ} (h : m ∣ n) {χ : Gal(L/F) →* (ZMod n)ˣ}
    {y : Additive (powerClassQuotient Lˣ n)}
    (hy : y ∈ (powerClassRepresentation (K := F) (L := L) n).charEigenspace χ) :
    (powerClassReduce h).toAdditive y ∈
      (powerClassRepresentation (K := F) (L := L) m).charEigenspace ((ZMod.unitsMap h).comp χ) := by
  refine (mem_charEigenspace_iff _ _).2 fun σ ↦ ?_
  have hσ := congr((powerClassReduce h).toAdditive $((mem_charEigenspace_iff _ _).1 hy σ))
  rw [← ZMod.natCast_zmod_val (χ σ : ZMod n), Nat.cast_smul_eq_nsmul, map_nsmul] at hσ
  rw [MonoidHom.comp_apply, ZMod.unitsMap_val, ZMod.cast_eq_val, Nat.cast_smul_eq_nsmul, ← hσ]
  simp [powerClassMap_powerClassReduce]

section Reduction

variable {m : ℕ} {Δ : Subgroup Fˣ}

/-- **The classes that become trivial in a Kummer extension are invariant.** Let `L` contain the
`n`-th roots of unity, let `E = L(Δ^{1/n})` for a subgroup `Δ` of `Fˣ`, and let `m ∣ n`. Then
`Gal(L/F)` acts trivially on the kernel of `Lˣ ⧸ (Lˣ)ᵐ → Eˣ ⧸ (Eˣ)ᵐ`. -/
theorem powerClassRepresentation_apply_eq_self_of_powerClassMap_eq_zero
    [HasEnoughRootsOfUnity L n] (h : m ∣ n)
    (htop : kummerField E n (Δ.map (Units.map (algebraMap F L : F →* L))) = ⊤)
    {v : Additive (powerClassQuotient Lˣ m)}
    (hv : (powerClassMap m (Units.map (algebraMap L E : L →* E))).toAdditive v = 0)
    (σ : Gal(L/F)) : powerClassRepresentation m σ v = v := by
  -- A representative `u` of `v` is an `m`-th power in `E`, so `σ u / u` is one in `L`.
  obtain ⟨u, hu⟩ := powerClassHom_surjective Lˣ m v.toMul
  obtain rfl : ofMul (powerClassHom Lˣ m u) = v := toMul.injective hu
  have hu1 : powerClassHom Eˣ m (Units.map (algebraMap L E : L →* E) u) = 1 := by
    simpa using hv
  obtain ⟨x, hx⟩ := (Units.powerClassHom_eq_one_iff_exists_pow _).1 hu1
  obtain ⟨c, hc0, hc⟩ := exists_apply_eq_pow_mul_of_dvd_of_kummerField_map_eq_top h htop hx σ
  have hσu : Units.map (σ : L →* L) u = Units.mk0 c hc0 ^ m * u := Units.ext (by simpa using hc)
  simp [hσu]

/-- If `1` is the only `m`-th root of unity in `F`, the differences `χ⁻¹(σ) - 1`, for the cyclotomic
character `χ`, generate the unit ideal of `ℤ/m`. -/
private theorem span_range_inv_autToPow_sub_one_eq_top [IsGalois F L] [NeZero m] {ξ : L}
    (hξ : IsPrimitiveRoot ξ m) (hF : ∀ a : F, a ^ m = 1 → a = 1) :
    Ideal.span (Set.range fun σ : Gal(L/F) ↦
      (((hξ.autToPow F)⁻¹ σ : (ZMod m)ˣ) : ZMod m) - 1) = ⊤ := by
  rw [← hξ.span_range_autToPow_sub_one_eq_top hF, ← (Equiv.inv Gal(L/F)).surjective.range_comp]
  simp [Function.comp_def]

/-- **Classes in the inverse cyclotomic eigenspace are determined in a Kummer extension.** Let `L/F`
be a Galois extension containing the `n`-th roots of unity, let `E = L(Δ^{1/n})` for a subgroup `Δ`
of `Fˣ`, and let `m ∣ n` be such that `1` is the only `m`-th root of unity in `F`. Two classes in
`Lˣ ⧸ (Lˣ)ᵐ` on which `Gal(L/F)` acts through the inverse of the cyclotomic character modulo `m` are
equal if they have the same image in `Eˣ ⧸ (Eˣ)ᵐ`. -/
theorem eq_of_mem_charEigenspace_of_powerClassMap_eq [IsGalois F L] [HasEnoughRootsOfUnity L n]
    [NeZero m] (h : m ∣ n) {ξ : L} (hξ : IsPrimitiveRoot ξ m) (hF : ∀ a : F, a ^ m = 1 → a = 1)
    (htop : kummerField E n (Δ.map (Units.map (algebraMap F L : F →* L))) = ⊤)
    {y z : Additive (powerClassQuotient Lˣ m)}
    (hy : y ∈ (powerClassRepresentation (K := F) (L := L) m).charEigenspace (hξ.autToPow F)⁻¹)
    (hz : z ∈ (powerClassRepresentation (K := F) (L := L) m).charEigenspace (hξ.autToPow F)⁻¹)
    (hyz : (powerClassMap m (Units.map (algebraMap L E : L →* E))).toAdditive y =
      (powerClassMap m (Units.map (algebraMap L E : L →* E))).toAdditive z) : y = z :=
  sub_eq_zero.1 <| eq_zero_of_mem_charEigenspace_of_forall_apply_eq_self _ _
    (span_range_inv_autToPow_sub_one_eq_top hξ hF) (sub_mem hy hz)
    (powerClassRepresentation_apply_eq_self_of_powerClassMap_eq_zero h htop
      (by rw [map_sub, hyz, sub_self]))

end Reduction

/-- **Unique descent to the inverse cyclotomic eigenspace.** Let `L/F` be an abelian extension
containing a primitive `n`-th root of unity `ζ`, suppose that `1` is the only `n`-th root of unity
in `F`, and let `E = L(Δ^{1/n})` be the Kummer extension of `L` generated by the `n`-th roots of the
elements of a subgroup `Δ` of `Fˣ`. Let `x` be a power class of `E` which comes from `L`, and
suppose that every `F`-endomorphism of `E` with `ζ ↦ ζ ^ a` acts on `x` as multiplication by the
inverse `b` of `a` modulo `n`. Then `x` is the image of exactly one class in `Lˣ ⧸ (Lˣ)ⁿ` on which
`Gal(L/F)` acts through the inverse of the cyclotomic character. -/
theorem existsUnique_mem_charEigenspace_powerClassMap_eq [IsAbelianGalois F L]
    (hζ : IsPrimitiveRoot ζ n) (hF : ∀ a : F, a ^ n = 1 → a = 1)
    {Δ : Subgroup Fˣ} (htop : kummerField E n (Δ.map (Units.map (algebraMap F L : F →* L))) = ⊤)
    {x : Additive (powerClassQuotient Eˣ n)}
    (hx : x.toMul ∈ (powerClassMap n (Units.map (algebraMap L E : L →* E))).range)
    (hσ : ∀ (τ : E →ₐ[F] E) (a b : ℕ), τ (algebraMap L E ζ) = algebraMap L E ζ ^ a →
      a * b ≡ 1 [MOD n] → (powerClassMap n (Units.map (τ : E →* E))).toAdditive x = b • x) :
    ∃! y, y ∈ (powerClassRepresentation (K := F) (L := L) n).charEigenspace (hζ.autToPow F)⁻¹ ∧
      (powerClassMap n (Units.map (algebraMap L E : L →* E))).toAdditive y = x := by
  have : HasEnoughRootsOfUnity L n := ⟨⟨ζ, hζ⟩, inferInstance⟩
  obtain ⟨y, hy⟩ := hx
  obtain rfl : (powerClassMap n (Units.map (algebraMap L E : L →* E))).toAdditive (ofMul y) = x :=
    toMul.injective hy
  refine existsUnique_mem_charEigenspace_apply_eq_of_ker_apply_eq_self
    (powerClassRepresentation n) (hζ.autToPow F)⁻¹ (span_range_inv_autToPow_sub_one_eq_top hζ hF)
    (fun σ τ ↦ by rw [commute_iff_eq, ← map_mul, ← map_mul, mul_comm' σ τ])
    (f := (powerClassMap n (Units.map (algebraMap L E : L →* E))).toAdditive.toZModLinearMap n)
    (fun v hv ↦ powerClassRepresentation_apply_eq_self_of_powerClassMap_eq_zero dvd_rfl htop hv)
    fun σ ↦ ?_
  obtain ⟨τ, hτ⟩ := exists_algHom_apply_algebraMap_of_kummerField_map_eq_top
    (hζ.map_of_injective (algebraMap L E).injective) htop σ
  have hcomp : (Units.map (algebraMap L E : L →* E)).comp (Units.map (σ : L →* L)) =
      (Units.map (τ : E →* E)).comp (Units.map (algebraMap L E : L →* E)) :=
    MonoidHom.ext fun u ↦ Units.ext (by simp [hτ])
  have hab : (hζ.autToPow F σ : ZMod n).val * ((hζ.autToPow F σ)⁻¹ : (ZMod n)ˣ).val.val ≡ 1
      [MOD n] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simp)
  have h := hσ τ _ _ (by rw [hτ, ← map_pow, hζ.autToPow_spec F]) hab
  rw [inv_apply, ← ZMod.natCast_zmod_val (((hζ.autToPow F σ)⁻¹ : (ZMod n)ˣ) : ZMod n),
    Nat.cast_smul_eq_nsmul]
  refine Eq.trans ?_ h
  simp only [AddMonoidHom.coe_toZModLinearMap, powerClassRepresentation_apply,
    MonoidHom.toAdditive_apply_apply, toMul_ofMul, ← MonoidHom.comp_apply, ← powerClassMap_comp,
    hcomp]

end TauCeti
