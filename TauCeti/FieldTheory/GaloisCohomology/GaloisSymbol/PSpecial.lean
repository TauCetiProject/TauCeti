/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BrauerGroup.Basic
public import TauCeti.FieldTheory.GaloisCohomology.GaloisSymbol.Basic
public import TauCeti.RingTheory.Norm.Units
import Mathlib.FieldTheory.KummerExtension
import TauCeti.Algebra.BrauerGroup.Index
import TauCeti.Algebra.BrauerGroup.Trivial
import TauCeti.Algebra.CrossedProduct.Cyclic.Norm
import TauCeti.Algebra.Polynomial.Splits
import TauCeti.Algebra.SymbolAlgebra.CrossedProduct
import TauCeti.FieldTheory.Galois.Cyclic
import TauCeti.FieldTheory.GaloisCohomology.GaloisSymbol.Descent
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.MilnorK.Hilbert90
import TauCeti.FieldTheory.PrimeToClosure
import TauCeti.FieldTheory.Separable.PrimeDegree
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.GaloisSymbol
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.SymbolAlgebra
import TauCeti.RingTheory.MilnorK.Divisible
import TauCeti.RingTheory.MilnorK.Transfer.Norm

/-!
# The Galois symbol over fields with `K₂ / p = 0`

Let `p` be a prime number and `F` a field in which `p` is invertible, all of whose finite extensions
have degree a power of `p`. Every field has an algebraic extension of this kind, a prime-to-`p`
closure (`TauCeti.exists_finrank_eq_pow_of_maximal_isPExtension_of_isAlgClosure`). This file proves
that `K₂(F)` is `p`-divisible if and only if the Brauer group of `F` is trivial. In that case the
Galois symbol `K₂(F)/n → H²(G_F, μₙ^{⊗2})` is bijective for every power `n` of `p`, since both sides
vanish. This is the case of the Merkurjev–Suslin theorem to which the general one is reduced, by
passing to a large extension of the field that kills `K₂ / p`.

Such a field `F` contains the `p`-th roots of unity, so its extensions of degree `p` that are normal
are the `F(ᵖ√b)`. The two properties are compared through the norms from these extensions.

* By the Kummer pairing, `a` is a norm from `F(ᵖ√b)` when `{a, b}` is divisible by `p`. So the norms
  from `F(ᵖ√b)` are onto if `K₂(F)` is `p`-divisible.
* When the norm from a cyclic extension `M / F` of degree `p` is onto, Hilbert's Theorem 90 for
  `K₂` holds for `M / F`, and it follows that `K₂(M)` is again `p`-divisible
  (`TauCeti.MilnorK.surjective_finrank_nsmul_degree_of_normUnits_surjective`). Moreover
  `Br(F) → Br(M)` is injective (`TauCeti.BrauerGroup.baseChange_injective_iff_normGroup_eq_top`).
* Every finite extension of `F` is a tower of normal extensions of degree `p`. So `K₂(E)` is
  `p`-divisible for every finite `E / F`, and a Brauer class of `F` that is split by `E` is trivial.
* Conversely, if `Br(F) = 0` then `b` is a norm from `F(ᵖ√a)`, and `{a, b}` is divisible by `p` by
  the projection formula (`TauCeti.MilnorK.exists_nsmul_eq_symbol_norm`).

If `p` is not prime, the condition on the degrees says that `F` is algebraically closed, and the
statements remain true.

## Main results

* `TauCeti.MilnorK.normGroup_eq_top_of_surjective_nsmul`: if `K₂(F)` is `n`-divisible and `F`
  contains a primitive `n`-th root of unity, every unit of `F` is a norm from `F(ⁿ√b)`.
* `TauCeti.MilnorK.surjective_nsmul_degree_two_of_subsingleton_brauerGroup`: if `Br(F) = 0` and `F`
  contains a primitive `n`-th root of unity, then `K₂(F)` is `n`-divisible.
* `TauCeti.MilnorK.surjective_nsmul_degree_two_of_finiteDimensional`: over `F` as above, if `K₂(F)`
  is `p`-divisible, so is `K₂(E)` for every finite extension `E / F`.
* `TauCeti.MilnorK.surjective_nsmul_degree_two_iff_subsingleton_brauerGroup`: over `F` as above,
  `K₂(F)` is `p`-divisible if and only if `Br(F) = 0`.
* `TauCeti.galoisSymbolMod_two_bijective_of_surjective_nsmul`: the Galois symbol on `K₂(F)/p^r` is
  then bijective.

## References

* A. S. Merkurjev, A. A. Suslin, *K-cohomology of Severi–Brauer varieties and the norm residue
  homomorphism*, Math. USSR Izvestiya 21 (1983), 307–340.
* P. Gille, T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Cambridge University Press
  (2006), Chapter 8.
-/

public section

open IntermediateField Module Polynomial TauCeti.ClassFieldTheory

universe u

namespace TauCeti

variable {F : Type u} [Field F]

/-! ### Fields containing the roots of unity -/

namespace MilnorK

section RootsOfUnity

variable {n : ℕ} [NeZero n] {ζ : F}

/-- **Every unit is a norm from `F(ⁿ√b)` when `K₂(F)` is divisible by `n`.** Here `F` contains a
primitive `n`-th root of unity `ζ`, and `E = F(s)` with `s ^ n = b`. -/
theorem normGroup_eq_top_of_surjective_nsmul (hζ : IsPrimitiveRoot ζ n)
    (hK : Function.Surjective fun x : degree F 2 ↦ n • x) {E : Type u} [Field E] [Algebra F E]
    {b : Fˣ} {s : E} (hs : s ^ n = algebraMap F E b) (hgen : F⟮s⟯ = ⊤) : normGroup F E = ⊤ := by
  refine eq_top_iff.2 fun a _ ↦ (kummerBrauerClass_eq_zero_iff_mem_normGroup hζ a b hs hgen).1 ?_
  obtain ⟨y, hy⟩ := hK ((degreeTwoEquiv F).symm (SymbolGroup.symbol a b))
  rw [← brauerSymbol_symbol, ← (degreeTwoEquiv F).apply_symm_apply (SymbolGroup.symbol a b), ← hy]
  simp

/-- **`K₂(F)` is divisible by `n` when the Brauer group of `F` is trivial** and `F` contains a
primitive `n`-th root of unity. -/
theorem surjective_nsmul_degree_two_of_subsingleton_brauerGroup (hζ : IsPrimitiveRoot ζ n)
    [Subsingleton (BrauerGroup.{u, u} F)] : Function.Surjective fun x : degree F 2 ↦ n • x := by
  suffices H : ∀ x : SymbolGroup F, ∃ y, n • y = x by
    intro x
    obtain ⟨y, hy⟩ := H (degreeTwoEquiv F x)
    exact ⟨(degreeTwoEquiv F).symm y, (degreeTwoEquiv F).injective (by simp [← hy])⟩
  intro x
  induction x using SymbolGroup.induction_on with
  | symbol a b =>
    -- `(a, b)_ζ` is split, so `b` is a norm from `F(α)`, where `α ^ n = a`
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) a)
      (NeZero.pos n)
    have hs : AdjoinSimple.gen F α ^ n = algebraMap F F⟮α⟯ a :=
      IntermediateField.AdjoinSimple.gen_pow_eq_algebraMap_iff.2 hα
    have hb : b ∈ normGroup F F⟮α⟯ :=
      (SymbolAlgebra.brauerClass_eq_one_iff_mem_normGroup hζ a.ne_zero hs
        (IntermediateField.adjoin_adjoinSimple_gen_eq_top _)).1 (Subsingleton.elim _ _)
    obtain ⟨u, rfl⟩ := mem_normGroup_iff_exists_normUnits.1 hb
    simpa [Algebra.unitsMap_norm_eq_normUnits] using exists_nsmul_eq_symbol_norm hs u
  | add x y hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, smul_add n x y⟩

end RootsOfUnity

end MilnorK

/-! ### Fields whose finite extensions have `p`-power degree -/

section PowDegree

variable {p : ℕ}
  (hF : ∀ (K : Type u) [Field K] [Algebra F K] [FiniteDimensional F K], ∃ k, finrank F K = p ^ k)

include hF

/-- `F` is algebraically closed unless `p` is prime. -/
private theorem isAlgClosed_of_not_prime (hp : ¬p.Prime) : IsAlgClosed F := by
  refine .of_exists_root F fun g _ hg ↦ exists_root_of_degree_eq_one ?_
  have := Fact.mk hg
  have := (AdjoinRoot.powerBasis hg.ne_zero).finite
  have h1 := not_imp_comm.1 (prime_of_forall_finrank_eq_pow (E := AdjoinRoot g) hF) hp
  rw [(AdjoinRoot.powerBasis hg.ne_zero).finrank, AdjoinRoot.powerBasis_dim] at h1
  exact (degree_eq_iff_natDegree_eq_of_pos one_pos).2 h1

/-- `F` contains a primitive `p`-th root of unity. -/
private theorem exists_isPrimitiveRoot (hp : p.Prime) (hpF : IsUnit (p : F)) :
    ∃ ζ : F, IsPrimitiveRoot ζ p := by
  have : NeZero (p : F) := ⟨hpF.ne_zero⟩
  have hdeg : (cyclotomic p F).natDegree = p - 1 := by
    rw [natDegree_cyclotomic, Nat.totient_prime hp]
  have hs : (cyclotomic p F).Splits :=
    .of_natDegree_lt_of_forall_irreducible_natDegree_eq_pow
      (fun _ ↦ exists_natDegree_eq_pow_of_forall_finrank_eq_pow hF) (by have := hp.pos; omega)
  obtain ⟨ζ, hζ⟩ := hs.exists_eval_eq_zero
    (natDegree_pos_iff_degree_pos.1 (by have := hp.two_le; omega)).ne'
  exact ⟨ζ, isRoot_cyclotomic_iff.1 hζ⟩

/-- **The step of the induction on the degree.** If `K₂(F)` is `p`-divisible, every nontrivial
finite extension `E / F` contains a cyclic extension `M / F` of degree `p` whose norm is onto, and
`K₂(M)` is again `p`-divisible. -/
private theorem exists_cyclic_normGroup_eq_top (hpF : IsUnit (p : F))
    (hK : Function.Surjective fun x : MilnorK.degree F 2 ↦ p • x)
    {E : Type u} [Field E] [Algebra F E] [FiniteDimensional F E] (h : finrank F E ≠ 1) :
    ∃ M : IntermediateField F E, finrank M E < finrank F E ∧ IsGalois F M ∧
      IsCyclic Gal(M/F) ∧ normGroup F M = ⊤ ∧
      Function.Surjective fun x : MilnorK.degree M 2 ↦ p • x := by
  have hp := prime_of_forall_finrank_eq_pow hF h
  obtain ⟨M, _, hM⟩ := exists_normal_finrank_eq_of_forall_finrank_eq_pow hF h
  have : Algebra.IsSeparable F M :=
    Algebra.isSeparable_of_cast_finrank_ne_zero (by rw [hM]; exact hpF.ne_zero)
  have : IsGalois F M := {}
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic Gal(M/F) := isCyclic_of_prime_card (by rw [IsGalois.card_aut_eq_finrank, hM])
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot hF hp hpF
  -- `M` is generated by a `p`-th root of some `b ∈ Fˣ`
  obtain ⟨s, ⟨b, hb⟩, hs⟩ := exists_root_adjoin_eq_top_of_isCyclic F M
    ⟨ζ, (mem_primitiveRoots finrank_pos).2 (hM ▸ hζ)⟩
  rw [hM] at hb
  have hb0 : b ≠ 0 := by
    rintro rfl
    obtain rfl : s = 0 := by simpa [hp.ne_zero] using hb.symm
    have : finrank F M = 1 := by simpa [bot_eq_top_iff_finrank_eq_one] using hs
    exact hp.ne_one (hM.symm.trans this)
  have hN : normGroup F M = ⊤ :=
    MilnorK.normGroup_eq_top_of_surjective_nsmul hζ hK (b := Units.mk0 b hb0) hb.symm hs
  refine ⟨M, ?_, inferInstance, inferInstance, hN, ?_⟩
  · rw [← finrank_mul_finrank F M E, hM]
    exact lt_mul_of_one_lt_left finrank_pos hp.one_lt
  · have := MilnorK.surjective_finrank_nsmul_degree_of_normUnits_surjective (hM ▸ hp)
      (fun f hf ↦ .of_natDegree_lt_of_forall_irreducible_natDegree_eq_pow
        (fun _ ↦ exists_natDegree_eq_pow_of_forall_finrank_eq_pow hF) (hM ▸ hf))
      (normGroup_eq_top_iff.1 hN) (hM.symm ▸ hK)
    rwa [hM] at this

/-- **Divisibility of `K₂` passes to finite extensions.** Let `p` be invertible in `F`, and suppose
that every finite extension of `F` has degree a power of `p`. If `K₂(F)` is `p`-divisible, then so
is `K₂(E)` for every finite extension `E / F`. -/
theorem MilnorK.surjective_nsmul_degree_two_of_finiteDimensional (hpF : IsUnit (p : F))
    (hK : Function.Surjective fun x : degree F 2 ↦ p • x)
    (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E] :
    Function.Surjective fun x : degree E 2 ↦ p • x := by
  induction hd : finrank F E using Nat.strong_induction_on generalizing F with
  | _ d ih =>
    subst hd
    by_cases h : finrank F E = 1
    · -- `E` is isomorphic to `F`
      let e := RingEquiv.ofBijective (algebraMap F E)
        (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 h)
      intro x
      obtain ⟨y, hy⟩ := hK (degreeMap (e.symm : E →+* F) 2 x)
      refine ⟨degreeMap (e : F →+* E) 2 y, ?_⟩
      simp only at hy ⊢
      rw [← map_nsmul, hy, degreeMap_degreeMap, RingEquiv.comp_symm, degreeMap_id,
        LinearMap.id_apply]
    · obtain ⟨M, hlt, -, -, -, hKM⟩ := exists_cyclic_normGroup_eq_top hF hpF hK h
      exact ih _ hlt (exists_finrank_eq_pow_of_forall_finrank_eq_pow hF)
        (by simpa using hpF.map (algebraMap F M)) hKM rfl

/-- A Brauer class of `F` split by a finite extension is trivial, if `K₂(F)` is `p`-divisible. -/
private theorem eq_one_of_baseChange_eq_one (hpF : IsUnit (p : F))
    (hK : Function.Surjective fun x : MilnorK.degree F 2 ↦ p • x)
    {E : Type u} [Field E] [Algebra F E] [FiniteDimensional F E] {x : BrauerGroup.{u, u} F}
    (hx : BrauerGroup.baseChange F E x = 1) : x = 1 := by
  induction hd : finrank F E using Nat.strong_induction_on generalizing F with
  | _ d ih =>
    subst hd
    by_cases h : finrank F E = 1
    · exact BrauerGroup.index_eq_one_iff.1 <|
        Nat.dvd_one.1 (h ▸ BrauerGroup.index_dvd_finrank_of_baseChange_eq_one hx)
    · obtain ⟨M, hlt, _, _, hN, hKM⟩ := exists_cyclic_normGroup_eq_top hF hpF hK h
      refine (injective_iff_map_eq_one _).1
        (BrauerGroup.baseChange_injective_iff_normGroup_eq_top.2 hN) x ?_
      refine ih _ hlt (exists_finrank_eq_pow_of_forall_finrank_eq_pow hF)
        (by simpa using hpF.map (algebraMap F M)) hKM ?_ rfl
      rw [← MonoidHom.comp_apply, BrauerGroup.baseChange_comp, hx]

/-- **`K₂(F)` is `p`-divisible if and only if the Brauer group of `F` is trivial**, for a field `F`
in which `p` is invertible and all of whose finite extensions have degree a power of `p`. -/
theorem MilnorK.surjective_nsmul_degree_two_iff_subsingleton_brauerGroup (hpF : IsUnit (p : F)) :
    (Function.Surjective fun x : degree F 2 ↦ p • x) ↔ Subsingleton (BrauerGroup.{u, u} F) := by
  refine ⟨fun hK ↦ subsingleton_of_forall_eq 1 fun x ↦ ?_, fun _ ↦ ?_⟩
  · obtain ⟨E, _, _, _, -, -, hx⟩ := BrauerGroup.exists_finrank_eq_index_and_baseChange_eq_one x
    exact eq_one_of_baseChange_eq_one hF hpF hK hx
  · by_cases hp : p.Prime
    · have : NeZero p := ⟨hp.ne_zero⟩
      obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot hF hp hpF
      exact surjective_nsmul_degree_two_of_subsingleton_brauerGroup hζ
    · have := isAlgClosed_of_not_prime hF hp
      exact (bijective_nsmul_degree_of_isAlgClosed (by rintro rfl; simp at hpF) le_rfl).2

/-- **The Merkurjev–Suslin theorem for fields with `K₂ / p = 0`.** Suppose that every finite
extension of `F` has degree a power of `p`, and that `K₂(F)` is `p`-divisible. Then for every power
`p ^ r` invertible in `F`, the Galois symbol `K₂(F)/p^r → H²(G_F, μ_{p^r}^{⊗2})` is bijective: both
sides vanish. -/
theorem galoisSymbolMod_two_bijective_of_surjective_nsmul {r : ℕ} (hr : IsUnit ((p ^ r : ℕ) : F))
    (hK : Function.Surjective fun x : MilnorK.degree F 2 ↦ p • x) :
    Function.Bijective (galoisSymbolMod hr (h := 2) two_ne_zero) := by
  by_cases hp : p.Prime
  swap
  · have := isAlgClosed_of_not_prime hF hp
    exact galoisSymbolMod_bijective_of_isSepClosed hr two_ne_zero
  refine galoisSymbolMod_two_bijective_of_forall_prime hr fun q hq hq' hqr ↦ ?_
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq' hp).1 (hq'.dvd_of_dvd_pow hqr)
  refine ⟨(galoisSymbolMod_injective_iff hq _).2 fun x _ ↦ hK x,
    (galoisSymbolMod_surjective_iff hq _).2 fun y ↦ ⟨0, ?_⟩⟩
  -- `H²(G_F, μ_q^{⊗2})` embeds in the trivial group `Br(F)`
  have : NeZero q := ⟨hq'.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot hF hq' hq
  have := (MilnorK.surjective_nsmul_degree_two_iff_subsingleton_brauerGroup hF hq).1 hK
  have := (brauerGroupEquivBr F).symm.toEquiv.subsingleton
  exact h2MuTensorToBr_injective ζ hζ (Subsingleton.elim _ _)

end PowDegree

end TauCeti
