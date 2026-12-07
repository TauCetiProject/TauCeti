/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GL2.Sigma0
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Basic
import TauCeti.GroupTheory.Coset.RightCosetFamily
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.PrimeCosets

/-!
# Hecke operators on modular symbols with values in a representation

Let `V` be an `R`-module with a right action `v ↦ v ∣ δ` of the monoid `Σ₀(N)` of integral matrices
`!![a, b; c, d]` with nonzero determinant, `N ∣ c` and `gcd(a, N) = 1`
(`HeckeRing.GL2.Sigma0 N`), recorded as a representation `act` of `Σ₀(N)ᵐᵒᵖ`. The **slash** of an
additive map `φ : Δ₀ → V` on the degree-zero divisors on the cusps by `δ ∈ Σ₀(N)` is
`(φ ∣ δ)(D) = φ(δ D) ∣ δ`, where `δ` acts on the divisors by Möbius transformations through
`Σ₀(N) → GL(2, ℚ)`. It is a right action: `φ ∣ (δ ε) = (φ ∣ δ) ∣ ε`.

Let `ρ` be a representation of a subgroup `Γ ≤ Γ₀(N)` on `V`. The **action predicate**
`TauCeti.ModularSymbol.IsSlashExtension act ρ` asks that the right action restricts on `Γ` to the
right action underlying `ρ`, `v ∣ γ = ρ(γ⁻¹) v`. Then the modular symbols `Symb_Γ(V)`, the
additive maps with `φ(γ D) = ρ(γ) φ(D)`, are exactly the additive maps fixed by the slash of every
`γ ∈ Γ`, and the slash of a modular symbol by `δ` depends only on the right coset `Γ δ`.

So for a double coset `Γ g Γ = ⊔ᵢ Γ δᵢ` with `δᵢ ∈ Σ₀(N)`, the sum `∑ᵢ φ ∣ δᵢ` is independent of
the representatives chosen and is again a modular symbol: right multiplication by `γ ∈ Γ`
permutes the right cosets. At level `Γ₀(N)` and a prime `p`, the right cosets of
`Γ₀(N) diag(1, p) Γ₀(N)` are named by `!![1, b; 0, p]` for `0 ≤ b < p`, together with
`!![p, 0; 0, 1]` when `p ∤ N`, which gives the Hecke operators of Pollack–Stevens
`φ ∣ T_p = φ ∣ !![p, 0; 0, 1] + ∑_{b < p} φ ∣ !![1, b; 0, p]` for `p ∤ N` and
`φ ∣ U_p = ∑_{b < p} φ ∣ !![1, b; 0, p]` for `p ∣ N`. Both preserve `Symb_{Γ₀(N)}(V)`.

These coset arguments use only that `Σ₀(N)` acts on the right on a module and that `Γ` fixes the
vector acted on, so they are proved for an arbitrary right action of `Σ₀(N)`, recorded as a
representation of `Σ₀(N)ᵐᵒᵖ`, and specialised to the slash, viewed as such a representation
(`TauCeti.ModularSymbol.slashRep`). The slash of functions on the cusps, whose fixed points are the
boundary symbols, is another instance
(`TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Eisenstein`).

## Main definitions

* `TauCeti.ModularSymbol.slash act δ`: the slash `φ ↦ φ ∣ δ` by `δ ∈ Σ₀(N)` on additive maps
  `Δ₀ →+ V`.
* `TauCeti.ModularSymbol.slashRep act`: the slash as a representation of `Σ₀(N)ᵐᵒᵖ`.
* `TauCeti.ModularSymbol.IsSlashExtension act ρ`: the action predicate, `act(γ) = ρ(γ⁻¹)` on `Γ`.
* `TauCeti.ModularSymbol.slashSum act δ`: the sum `φ ↦ ∑ᵢ φ ∣ δᵢ` over a finite family in
  `Σ₀(N)`.
* `TauCeti.ModularSymbol.heckeU act q`: `U_q`, the sum over `!![1, b; 0, q]`, `0 ≤ b < q`.
* `TauCeti.ModularSymbol.heckeT act p`: `T_p` for a prime `p`, which adds the term
  `!![p, 0; 0, 1]` to `U_p` when `p ∤ N`. It is the operator of the double coset
  `Γ₀(N) diag(1, p) Γ₀(N)`, and it equals `U_p` when `p ∣ N`.
* `TauCeti.ModularSymbol.slashSumSymb`, `TauCeti.ModularSymbol.heckeTSymb`,
  `TauCeti.ModularSymbol.heckeUSymb`: these operators as endomorphisms of the modular symbols.

## Main results

* `TauCeti.ModularSymbol.slash_one`, `TauCeti.ModularSymbol.slash_mul`: the slash is a right
  action; `TauCeti.ModularSymbol.slash_slash` is its applied form.
* `TauCeti.ModularSymbol.apply_eq_of_rightCoset_eq`,
  `TauCeti.ModularSymbol.sum_apply_eq_of_iUnion_eq`, `TauCeti.ModularSymbol.apply_sum_apply_eq`: for
  a right action of `Σ₀(N)` and a vector fixed by `Γ ≤ Γ₀(N)`, the action of `δ` depends only on the
  right coset `Γ δ`, a sum over right-coset representatives does not depend on the representatives,
  and the sum over the right cosets of a double coset `Γ g Γ` is again fixed by `Γ`.
* `TauCeti.ModularSymbol.apply_sum_upperTri_apply_eq`,
  `TauCeti.ModularSymbol.apply_scale_add_sum_upperTri_apply_eq`: the sums of `U_q` and `T_p`
  preserve the vectors fixed by `Γ₀(N)`.
* `TauCeti.ModularSymbol.mem_symb_iff_slash_eq`: for `Γ ≤ Γ₀(N)`, the modular symbols are the
  additive maps fixed by the slash of `Γ`.
* `TauCeti.ModularSymbol.slash_eq_of_rightCoset_eq`: on a modular symbol, the slash by `δ` depends
  only on the right coset `Γ δ`.
* `TauCeti.ModularSymbol.slashSum_eq_of_iUnion_eq`: two families naming the same right cosets
  without repetition have the same sum on modular symbols.
* `TauCeti.ModularSymbol.slashSum_mem_symb`: the sum over a set of representatives of the right
  cosets of a double coset `Γ g Γ` preserves `Symb_Γ(V)`.
* `TauCeti.ModularSymbol.heckeT_mem_symb`, `TauCeti.ModularSymbol.heckeU_mem_symb`: `T_p` for every
  prime `p` and `U_q` for a prime `q ∣ N` preserve `Symb_{Γ₀(N)}(V)`.

## References

* R. Pollack and G. Stevens, *Overconvergent modular symbols and `p`-adic `L`-functions*,
  Ann. Sci. Éc. Norm. Supér. (4) **44** (2011), 1–42, §2.1.
* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.4.
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup HeckeRing.GL2 HeckeRing.GLn MulOpposite
  DoubleCoset
open scoped MatrixGroups Pointwise

namespace TauCeti.ModularSymbol

open ModularSymbols

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] {N : ℕ}
  (act : Representation R (Sigma0 N)ᵐᵒᵖ V)

/-! ### The slash action of `Σ₀(N)` -/

/-- **The slash of an additive map on `Δ₀` by `δ ∈ Σ₀(N)`**: `(φ ∣ δ)(D) = φ(δ D) ∣ δ`, where `δ`
acts on the degree-zero divisors by Möbius transformations through `Σ₀(N) → GL(2, ℚ)` and on `V`
through the right action `act`. -/
noncomputable def slash (δ : Sigma0 N) : (degreeZero ℤ →+ V) →ₗ[R] (degreeZero ℤ →+ V) where
  toFun φ :=
    (act (op δ)).toAddMonoidHom.comp (φ.comp (degreeZeroGLRep ℤ (Sigma0.toGL N δ)).toAddMonoidHom)
  map_add' φ ψ := by
    ext D
    simp
  map_smul' a φ := by
    ext D
    simp

/-- The value of `φ ∣ δ` at a divisor `D`. -/
@[simp]
theorem slash_apply (δ : Sigma0 N) (φ : degreeZero ℤ →+ V) (D : degreeZero ℤ) :
    slash act δ φ D = act (op δ) (φ (degreeZeroGLRep ℤ (Sigma0.toGL N δ) D)) :=
  (rfl)

/-- The identity matrix slashes trivially. -/
@[simp]
theorem slash_one : slash act 1 = LinearMap.id := by
  ext φ D
  simp

/-- **The slash is a right action**: `φ ∣ (δ ε) = (φ ∣ δ) ∣ ε`. -/
theorem slash_mul (δ ε : Sigma0 N) : slash act (δ * ε) = slash act ε ∘ₗ slash act δ := by
  ext φ D
  simp

/-- The slash by `δ` followed by the slash by `ε` is the slash by `δ ε`:
`φ ∣ δ ∣ ε = φ ∣ (δ ε)`. -/
theorem slash_slash (δ ε : Sigma0 N) (φ : degreeZero ℤ →+ V) :
    slash act ε (slash act δ φ) = slash act (δ * ε) φ := by
  rw [slash_mul, LinearMap.comp_apply]

/-- The slash as a representation of `Σ₀(N)ᵐᵒᵖ` on the additive maps `Δ₀ →+ V`, so that the coset
arguments for right actions of `Σ₀(N)` below apply to it. -/
noncomputable def slashRep : Representation R (Sigma0 N)ᵐᵒᵖ (degreeZero ℤ →+ V) where
  toFun δ := slash act δ.unop
  map_one' := slash_one act
  map_mul' δ ε := slash_mul act ε.unop δ.unop

/-- The slash representation at `op δ` is the slash by `δ`. -/
@[simp]
theorem slashRep_op (δ : Sigma0 N) : slashRep act (op δ) = slash act δ :=
  (rfl)

/-! ### Vectors fixed by `Γ` under a right action of `Σ₀(N)`

The coset arguments behind the Hecke operators use only that `Σ₀(N)` acts on the right on a module
`M`, recorded as a representation `A` of `Σ₀(N)ᵐᵒᵖ`, and that the vector acted on is fixed by a
subgroup `Γ ≤ Γ₀(N)`. They are stated here in that generality: the slash on the additive maps
`Δ₀ →+ V` (`slashRep`) and the slash on the functions on the cusps
(`TauCeti.ModularSymbol.cuspSlashRep`) are both instances. -/

section Fixed

variable {M : Type*} [AddCommMonoid M] [Module R M] {A : Representation R (Sigma0 N)ᵐᵒᵖ M}
  {Γ : Subgroup SL(2, ℤ)} {m : M}

/-- **On a vector fixed by `Γ`, the action of `δ` depends only on the right coset `Γ δ`**: if
`m ∣ γ = m` for every `γ ∈ Γ ≤ Γ₀(N)` and `Γ δ = Γ δ'` in `GL(2, ℚ)`, then `m ∣ δ = m ∣ δ'`. -/
theorem apply_eq_of_rightCoset_eq (hΓ : Γ ≤ Gamma0 N)
    (hm : ∀ γ : Gamma0 N, (γ : SL(2, ℤ)) ∈ Γ → A (op (gamma0ToSigma0 N γ)) m = m)
    {δ δ' : Sigma0 N}
    (h : op (Sigma0.toGL N δ) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) =
      op (Sigma0.toGL N δ') • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ))) :
    A (op δ) m = A (op δ') m := by
  obtain ⟨γ, hγ, hγδ⟩ := Subgroup.mem_map.mp ((rightCoset_eq_iff _).mp h)
  -- `δ' = γ δ` in `Σ₀(N)`, by injectivity of `Σ₀(N) → GL(2, ℚ)`.
  have hδ' : δ' = gamma0ToSigma0 N ⟨γ, hΓ hγ⟩ * δ := Sigma0.toGL_injective <| by
    rw [map_mul, Sigma0.toGL_gamma0ToSigma0, hγδ, inv_mul_cancel_right]
  rw [hδ', op_mul, map_mul, mul_apply_eq_comp, hm _ hγ]

/-- **The sum over right-coset representatives does not depend on the representatives**: two
families in `Σ₀(N)` whose right cosets are pairwise distinct and have the same union give the same
sum `∑ᵢ m ∣ δᵢ` on every vector `m` fixed by `Γ`. -/
theorem sum_apply_eq_of_iUnion_eq (hΓ : Γ ≤ Gamma0 N)
    (hm : ∀ γ : Gamma0 N, (γ : SL(2, ℤ)) ∈ Γ → A (op (gamma0ToSigma0 N γ)) m = m)
    {ι ι' : Type*} [Fintype ι] [Fintype ι'] {δ : ι → Sigma0 N} {δ' : ι' → Sigma0 N}
    (h : ⋃ i, op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) =
      ⋃ j, op (Sigma0.toGL N (δ' j)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hδ : Function.Injective fun i ↦
      op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hδ' : Function.Injective fun j ↦
      op (Sigma0.toGL N (δ' j)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ))) :
    ∑ i, A (op (δ i)) m = ∑ j, A (op (δ' j)) m := by
  obtain ⟨e, he⟩ := Subgroup.exists_equiv_rightCoset_eq_of_iUnion_eq h hδ hδ'
  exact Fintype.sum_equiv e _ _ fun i ↦ apply_eq_of_rightCoset_eq hΓ hm (he i).symm

/-- **The sum over the right cosets of a double coset is fixed by `Γ`.** If `δ` is a finite family
in `Σ₀(N)` whose right cosets `Γ δᵢ` are pairwise distinct and cover the double coset `Γ g Γ` in
`GL(2, ℚ)`, and `m` is fixed by `Γ`, then so is `∑ᵢ m ∣ δᵢ`: right multiplication by `γ ∈ Γ`
permutes the right cosets. -/
theorem apply_sum_apply_eq (hΓ : Γ ≤ Gamma0 N)
    (hm : ∀ γ : Gamma0 N, (γ : SL(2, ℤ)) ∈ Γ → A (op (gamma0ToSigma0 N γ)) m = m)
    {ι : Type*} [Fintype ι] {δ : ι → Sigma0 N} {g : GL (Fin 2) ℚ}
    (hcover : doubleCoset g (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) (Γ.map (mapGL ℚ)) =
      ⋃ i, op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hinj : Function.Injective fun i ↦
      op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    {γ : Gamma0 N} (hγ : (γ : SL(2, ℤ)) ∈ Γ) :
    A (op (gamma0ToSigma0 N γ)) (∑ i, A (op (δ i)) m) = ∑ i, A (op (δ i)) m := by
  set c := gamma0ToSigma0 N γ
  have hc : Sigma0.toGL N c ∈ Γ.map (mapGL ℚ) := by
    rw [Sigma0.toGL_gamma0ToSigma0]
    exact Subgroup.mem_map_of_mem _ hγ
  -- The cosets of the shifted family `δᵢ c` are those of `δᵢ`, translated by `c`.
  have hshift (i : ι) :
      op (Sigma0.toGL N (δ i * c)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) =
        op (Sigma0.toGL N c) • op (Sigma0.toGL N (δ i)) •
          (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
    rw [map_mul, op_mul, mul_smul]
  calc A (op c) (∑ i, A (op (δ i)) m) = ∑ i, A (op (δ i * c)) m := by
        simp [map_sum, op_mul]
    _ = ∑ i, A (op (δ i)) m := by
      refine sum_apply_eq_of_iUnion_eq hΓ hm ?_ ?_ hinj
      · -- Right multiplication by `c ∈ Γ` preserves the double coset `Γ g Γ`.
        simp_rw [hshift, ← Set.smul_set_iUnion, ← hcover, op_smul_doubleCoset_of_mem hc]
      · simp_rw [hshift]
        exact (MulAction.injective (op (Sigma0.toGL N c))).comp hinj

/-- **The `U_q` sum of a `Γ₀(N)`-fixed vector is `Γ₀(N)`-fixed**, for a prime `q ∣ N`: the matrices
`!![1, b; 0, q]`, `b < q`, name the right cosets of `Γ₀(N) diag(1, q) Γ₀(N)`. -/
theorem apply_sum_upperTri_apply_eq {q : ℕ} [Fact q.Prime] (hqN : q ∣ N)
    (hm : ∀ γ : Gamma0 N, A (op (gamma0ToSigma0 N γ)) m = m) (γ : Gamma0 N) :
    A (op (gamma0ToSigma0 N γ)) (∑ b, A (op (Sigma0.upperTri N q b)) m) =
      ∑ b, A (op (Sigma0.upperTri N q b)) m := by
  have hq : q.Prime := Fact.out
  refine apply_sum_apply_eq le_rfl (fun γ _ ↦ hm γ) (g := natDiagGL 2 ![1, q]) ?_ ?_ γ.property
  · rw [doubleCoset_natDiagGL_Gamma0_eq_iUnion_rightCosets_of_dvd hq hqN]
    simp only [Sigma0.toGL_upperTri]
  · intro i j hij
    exact op_upperTriRep_smul_injective (G := Gamma0 N)
      (by simpa only [Sigma0.toGL_upperTri] using hij)

/-- **The `T_p` sum of a `Γ₀(N)`-fixed vector is `Γ₀(N)`-fixed**, for a prime `p`: the vector
`m ∣ !![p, 0; 0, 1] + ∑_{b < p} m ∣ !![1, b; 0, p]` when `p ∤ N`, and the `U_p` sum when `p ∣ N`.
These matrices name the right cosets of `Γ₀(N) diag(1, p) Γ₀(N)`. -/
theorem apply_scale_add_sum_upperTri_apply_eq {p : ℕ} [hp : Fact p.Prime]
    (hm : ∀ γ : Gamma0 N, A (op (gamma0ToSigma0 N γ)) m = m) (γ : Gamma0 N) :
    A (op (gamma0ToSigma0 N γ))
        ((if h : p.Coprime N then A (op (Sigma0.scale N p hp.out.pos h)) m else 0) +
          ∑ b, A (op (Sigma0.upperTri N p b)) m) =
      (if h : p.Coprime N then A (op (Sigma0.scale N p hp.out.pos h)) m else 0) +
        ∑ b, A (op (Sigma0.upperTri N p b)) m := by
  by_cases hpN : p ∣ N
  · have h : ¬ p.Coprime N := fun h ↦ hp.out.ne_one (Nat.Coprime.eq_one_of_dvd h hpN)
    simpa only [dite_eq_right h, zero_add] using apply_sum_upperTri_apply_eq hpN hm γ
  have hcop : p.Coprime N := (Nat.Prime.coprime_iff_not_dvd hp.out).mpr hpN
  -- The `p + 1` representatives, indexed by `Option (Fin p)`.
  let δ : Option (Fin p) → Sigma0 N
    | none => Sigma0.scale N p hp.out.pos hcop
    | some b => Sigma0.upperTri N p b
  have hT : (if h : p.Coprime N then A (op (Sigma0.scale N p hp.out.pos h)) m else 0) +
      ∑ b, A (op (Sigma0.upperTri N p b)) m = ∑ i, A (op (δ i)) m := by
    rw [dite_eq_left hcop, Fintype.sum_option]
  -- Each coset `Γ₀(N) δᵢ` is the coset of the representative `primeRep σ p i` of
  -- `Γ₀(N) diag(1, p) Γ₀(N)`, where `σ ∈ Γ₀(N)` has bottom row `(N, p)`.
  set σ := gamma0Twist N p hcop
  have hfun : (fun i ↦ op (Sigma0.toGL N (δ i)) •
      ((Gamma0 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ))) =
      fun i ↦ op (primeRep σ p i) • ((Gamma0 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
    funext i
    cases i with
    | none =>
      refine (rightCoset_eq_iff _).mpr ?_
      rw [primeRep_none, Sigma0.toGL_scale, mul_inv_cancel_right]
      exact Subgroup.mem_map_of_mem _ (gamma0Twist_mem_Gamma0 hcop)
    | some b =>
      rw [primeRep_some]
      exact congrArg (op · • _) (Sigma0.toGL_upperTri p b)
  rw [hT]
  refine apply_sum_apply_eq le_rfl (fun γ _ ↦ hm γ) (g := natDiagGL 2 ![1, p]) ?_ ?_ γ.property
  · rw [doubleCoset_natDiagGL_Gamma0_eq_iUnion_rightCosets_of_prime hp.out
      (gamma0Twist_apply_one_zero hcop) (gamma0Twist_apply_one_one hcop)]
    exact congrArg Set.iUnion hfun.symm
  · rw [hfun]
    exact op_primeRep_smul_injective hp.out.one_lt

end Fixed

/-! ### The action predicate -/

variable {Γ : Subgroup SL(2, ℤ)}

/-- **The action predicate**: the right action `act` of `Σ₀(N)` on `V` extends the representation
`ρ` of `Γ`, in the sense that `v ∣ γ = ρ(γ⁻¹) v` for every `γ ∈ Γ ∩ Γ₀(N)`. For `Γ ≤ Γ₀(N)` this is
the hypothesis under which `Symb_Γ(V)` is the set of additive maps fixed by the slash of `Γ`
(`mem_symb_iff_slash_eq`), so that sums of slashes over the right cosets of a double coset
`Γ g Γ` preserve it (`slashSum_mem_symb`). -/
structure IsSlashExtension (ρ : Representation R Γ V) : Prop where
  /-- On `γ ∈ Γ ∩ Γ₀(N)`, the right action is `v ↦ ρ(γ⁻¹) v`. -/
  apply_gamma0ToSigma0 (γ : Gamma0 N) (hγ : (γ : SL(2, ℤ)) ∈ Γ) :
    act (op (gamma0ToSigma0 N γ)) = ρ (⟨γ, hγ⟩ : Γ)⁻¹

/-- With trivial coefficients, the trivial action of `Σ₀(N)` extends the trivial representation of
`Γ`. -/
theorem isSlashExtension_trivial :
    IsSlashExtension (Representation.trivial R (Sigma0 N)ᵐᵒᵖ V) (Representation.trivial R Γ V) :=
  ⟨fun _ _ ↦ by ext; simp [Representation.trivial_apply]⟩

variable {act} {ρ : Representation R Γ V}

/-- The action predicate passes to a subgroup `Γ' ≤ Γ`, with the restricted representation. -/
theorem IsSlashExtension.comp_inclusion (hact : IsSlashExtension act ρ) {Γ' : Subgroup SL(2, ℤ)}
    (h : Γ' ≤ Γ) : IsSlashExtension act (ρ.comp (Subgroup.inclusion h)) :=
  ⟨fun γ hγ ↦ hact.apply_gamma0ToSigma0 γ (h hγ)⟩

/-- On a modular symbol, the slash by an element `γ` of `Γ ∩ Γ₀(N)` is trivial. -/
theorem slash_gamma0ToSigma0_eq_self (hact : IsSlashExtension act ρ) {φ : degreeZero ℤ →+ V}
    (hφ : φ ∈ symb ρ) {γ : Gamma0 N} (hγ : (γ : SL(2, ℤ)) ∈ Γ) :
    slash act (gamma0ToSigma0 N γ) φ = φ := by
  ext D
  have h := apply_degreeZeroRep hφ ⟨γ, hγ⟩ D
  rw [degreeZeroRep_apply] at h
  rw [slash_apply, Sigma0.toGL_gamma0ToSigma0, h, hact.apply_gamma0ToSigma0 γ hγ]
  simp [← mul_apply_eq_comp, ← map_mul]

/-- **The modular symbols are the additive maps fixed by the slash of `Γ`**: for `Γ ≤ Γ₀(N)` and
`act` extending `ρ`, `φ ∈ Symb_Γ(V)` if and only if `φ ∣ γ = φ` for every `γ ∈ Γ`. -/
theorem mem_symb_iff_slash_eq (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    {φ : degreeZero ℤ →+ V} :
    φ ∈ symb ρ ↔ ∀ γ : Γ, slash act (gamma0ToSigma0 N (Subgroup.inclusion hΓ γ)) φ = φ := by
  refine ⟨fun hφ γ ↦ slash_gamma0ToSigma0_eq_self hact hφ γ.property, fun h ↦ mem_symb_iff.mpr ?_⟩
  intro γ D
  have hD := DFunLike.congr_fun (h γ) D
  rw [slash_apply, Sigma0.toGL_gamma0ToSigma0, hact.apply_gamma0ToSigma0 _ γ.property] at hD
  rw [degreeZeroRep_apply, ← hD]
  simp [← mul_apply_eq_comp, ← map_mul]

/-- **On a modular symbol, the slash by `δ` depends only on the right coset `Γ δ`**: if
`Γ δ = Γ δ'` in `GL(2, ℚ)`, then `φ ∣ δ = φ ∣ δ'`. -/
theorem slash_eq_of_rightCoset_eq (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    {φ : degreeZero ℤ →+ V} (hφ : φ ∈ symb ρ) {δ δ' : Sigma0 N}
    (h : op (Sigma0.toGL N δ) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) =
      op (Sigma0.toGL N δ') • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ))) :
    slash act δ φ = slash act δ' φ := by
  simpa only [slashRep_op] using apply_eq_of_rightCoset_eq (A := slashRep act) hΓ
    (fun _ hγ ↦ by rw [slashRep_op, slash_gamma0ToSigma0_eq_self hact hφ hγ]) h

/-! ### Sums over right cosets -/

variable (act) in
/-- The sum `φ ↦ ∑ᵢ φ ∣ δᵢ` of the slashes by a finite family `δ` in `Σ₀(N)`. When the right cosets
`Γ δᵢ` are those of a double coset `Γ g Γ`, each named once, it is the Hecke operator of that
double coset on the modular symbols `Symb_Γ(V)` (`slashSum_mem_symb`), and it does not depend on
the representatives (`slashSum_eq_of_iUnion_eq`). -/
noncomputable def slashSum {ι : Type*} [Fintype ι] (δ : ι → Sigma0 N) :
    (degreeZero ℤ →+ V) →ₗ[R] (degreeZero ℤ →+ V) :=
  ∑ i, slash act (δ i)

/-- The defining equation of `slashSum`. -/
theorem slashSum_def {ι : Type*} [Fintype ι] (δ : ι → Sigma0 N) :
    slashSum act δ = ∑ i, slash act (δ i) :=
  (rfl)

/-- The value of `slashSum` on an additive map: `φ ↦ ∑ᵢ φ ∣ δᵢ`. -/
theorem slashSum_apply {ι : Type*} [Fintype ι] (δ : ι → Sigma0 N) (φ : degreeZero ℤ →+ V) :
    slashSum act δ φ = ∑ i, slash act (δ i) φ := by
  simp [slashSum]

/-- **The sum over right-coset representatives does not depend on the representatives**: two
families in `Σ₀(N)` whose right cosets are pairwise distinct and have the same union give the same
sum on every modular symbol. -/
theorem slashSum_eq_of_iUnion_eq (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    {φ : degreeZero ℤ →+ V} (hφ : φ ∈ symb ρ) {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {δ : ι → Sigma0 N} {δ' : ι' → Sigma0 N}
    (h : ⋃ i, op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) =
      ⋃ j, op (Sigma0.toGL N (δ' j)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hδ : Function.Injective fun i ↦
      op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hδ' : Function.Injective fun j ↦
      op (Sigma0.toGL N (δ' j)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ))) :
    slashSum act δ φ = slashSum act δ' φ := by
  simpa only [slashSum_apply, slashRep_op] using sum_apply_eq_of_iUnion_eq (A := slashRep act) hΓ
    (fun _ hγ ↦ by rw [slashRep_op, slash_gamma0ToSigma0_eq_self hact hφ hγ]) h hδ hδ'

/-- **The Hecke operator of a double coset preserves the modular symbols.** If `δ` is a finite
family in `Σ₀(N)` whose right cosets `Γ δᵢ` are pairwise distinct and cover the double coset
`Γ g Γ` in `GL(2, ℚ)`, then `φ ↦ ∑ᵢ φ ∣ δᵢ` maps `Symb_Γ(V)` to itself. -/
theorem slashSum_mem_symb (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    {ι : Type*} [Fintype ι] {δ : ι → Sigma0 N} {g : GL (Fin 2) ℚ}
    (hcover : doubleCoset g (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) (Γ.map (mapGL ℚ)) =
      ⋃ i, op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hinj : Function.Injective fun i ↦
      op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    {φ : degreeZero ℤ →+ V} (hφ : φ ∈ symb ρ) :
    slashSum act δ φ ∈ symb ρ :=
  (mem_symb_iff_slash_eq hact hΓ).mpr fun γ ↦ by
    simpa only [slashSum_apply, slashRep_op] using apply_sum_apply_eq (A := slashRep act) hΓ
      (fun _ hγ ↦ by rw [slashRep_op, slash_gamma0ToSigma0_eq_self hact hφ hγ]) hcover hinj
      γ.property

/-- **The Hecke operator of a double coset on the modular symbols**: `slashSum act δ` restricted to
an endomorphism of `Symb_Γ(V)`, when the right cosets `Γ δᵢ` are pairwise distinct and cover the
double coset `Γ g Γ` (`slashSum_mem_symb`). -/
noncomputable def slashSumSymb (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    {ι : Type*} [Fintype ι] {δ : ι → Sigma0 N} {g : GL (Fin 2) ℚ}
    (hcover : doubleCoset g (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) (Γ.map (mapGL ℚ)) =
      ⋃ i, op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hinj : Function.Injective fun i ↦
      op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ))) :
    symb ρ →ₗ[R] symb ρ :=
  (slashSum act δ).restrict fun _ ↦ slashSum_mem_symb hact hΓ hcover hinj

/-- The modular symbol `slashSumSymb hact hΓ hcover hinj φ` is `∑ᵢ φ ∣ δᵢ`. -/
@[simp]
theorem coe_slashSumSymb_apply (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    {ι : Type*} [Fintype ι] {δ : ι → Sigma0 N} {g : GL (Fin 2) ℚ}
    (hcover : doubleCoset g (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) (Γ.map (mapGL ℚ)) =
      ⋃ i, op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hinj : Function.Injective fun i ↦
      op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ))) (φ : symb ρ) :
    (slashSumSymb hact hΓ hcover hinj φ : degreeZero ℤ →+ V) = slashSum act δ φ :=
  (rfl)

/-! ### The Hecke operators `T_p` and `U_q` at level `Γ₀(N)` -/

variable (act) in
/-- **The Hecke operator `U_q`**: `φ ∣ U_q = ∑_{b < q} φ ∣ !![1, b; 0, q]`. For a prime `q ∣ N` it
is the operator of the double coset `Γ₀(N) diag(1, q) Γ₀(N)` and preserves `Symb_{Γ₀(N)}(V)`
(`heckeU_mem_symb`). -/
noncomputable def heckeU (q : ℕ) : (degreeZero ℤ →+ V) →ₗ[R] (degreeZero ℤ →+ V) :=
  slashSum act (Sigma0.upperTri N q)

/-- The defining equation of `heckeU`. -/
theorem heckeU_def (q : ℕ) :
    heckeU act q = slashSum act (Sigma0.upperTri N q) :=
  (rfl)

variable (act) in
/-- **The Hecke operator `T_p`** for a prime `p`:
`φ ∣ T_p = φ ∣ !![p, 0; 0, 1] + ∑_{b < p} φ ∣ !![1, b; 0, p]` when `p ∤ N`, and `T_p = U_p` when
`p ∣ N`. It is the operator of the double coset `Γ₀(N) diag(1, p) Γ₀(N)` and preserves
`Symb_{Γ₀(N)}(V)` (`heckeT_mem_symb`); for `p ∣ N` it is `U_p` (`heckeT_of_dvd`). -/
noncomputable def heckeT (p : ℕ) [hp : Fact p.Prime] :
    (degreeZero ℤ →+ V) →ₗ[R] (degreeZero ℤ →+ V) :=
  (if h : p.Coprime N then slash act (Sigma0.scale N p hp.out.pos h) else 0) + heckeU act p

/-- The defining equation of `heckeT`. -/
theorem heckeT_def (p : ℕ) [hp : Fact p.Prime] :
    heckeT act p =
      (if h : p.Coprime N then slash act (Sigma0.scale N p hp.out.pos h) else 0) + heckeU act p :=
  (rfl)

/-- The formula for `T_p` when `p` is coprime to `N`. -/
theorem heckeT_of_coprime {p : ℕ} [hp : Fact p.Prime] (hpN : p.Coprime N) :
    heckeT act p = slash act (Sigma0.scale N p hp.out.pos hpN) + heckeU act p := by
  rw [heckeT_def, dite_eq_left hpN]

/-- **`T_p = U_p` for `p ∣ N`**: the diagonal term is absent. -/
theorem heckeT_of_dvd {p : ℕ} [hp : Fact p.Prime] (hpN : p ∣ N) : heckeT act p = heckeU act p := by
  have h : ¬ p.Coprime N := fun h ↦ hp.out.ne_one (Nat.Coprime.eq_one_of_dvd h hpN)
  rw [heckeT_def, dite_eq_right h, zero_add]

variable {ρ : Representation R (Gamma0 N) V}

/-- **`U_q` preserves the modular symbols of level `Γ₀(N)`** for a prime `q ∣ N`. -/
theorem heckeU_mem_symb (hact : IsSlashExtension act ρ) {q : ℕ} [Fact q.Prime] (hqN : q ∣ N)
    {φ : degreeZero ℤ →+ V} (hφ : φ ∈ symb ρ) : heckeU act q φ ∈ symb ρ := by
  refine (mem_symb_iff_slash_eq hact le_rfl).mpr fun γ ↦ ?_
  simpa only [heckeU_def, slashSum_apply, slashRep_op] using
    apply_sum_upperTri_apply_eq (A := slashRep act) hqN
      (fun γ ↦ by rw [slashRep_op, slash_gamma0ToSigma0_eq_self hact hφ γ.property]) _

/-- **`T_p` preserves the modular symbols of level `Γ₀(N)`** for every prime `p`. -/
theorem heckeT_mem_symb (hact : IsSlashExtension act ρ) {p : ℕ} [Fact p.Prime]
    {φ : degreeZero ℤ →+ V} (hφ : φ ∈ symb ρ) : heckeT act p φ ∈ symb ρ := by
  refine (mem_symb_iff_slash_eq hact le_rfl).mpr fun γ ↦ ?_
  have h := apply_scale_add_sum_upperTri_apply_eq (A := slashRep act) (p := p)
    (fun γ ↦ by rw [slashRep_op, slash_gamma0ToSigma0_eq_self hact hφ γ.property])
    (Subgroup.inclusion le_rfl γ)
  simp only [slashRep_op] at h
  simpa only [heckeT_def, heckeU_def, slashSum_apply, LinearMap.add_apply,
    apply_dite (fun f : (degreeZero ℤ →+ V) →ₗ[R] (degreeZero ℤ →+ V) ↦ f φ),
    LinearMap.zero_apply] using h

/-- **`U_q` on the modular symbols of level `Γ₀(N)`**, for a prime `q ∣ N`: the restriction of
`heckeU act q` to an endomorphism of `Symb_{Γ₀(N)}(V)` (`heckeU_mem_symb`). -/
noncomputable def heckeUSymb (hact : IsSlashExtension act ρ) (q : ℕ) [Fact q.Prime] (hqN : q ∣ N) :
    symb ρ →ₗ[R] symb ρ :=
  (heckeU act q).restrict fun _ ↦ heckeU_mem_symb hact hqN

/-- The modular symbol `heckeUSymb hact q hqN φ` is `φ ∣ U_q`. -/
@[simp]
theorem coe_heckeUSymb_apply (hact : IsSlashExtension act ρ) (q : ℕ) [Fact q.Prime] (hqN : q ∣ N)
    (φ : symb ρ) : (heckeUSymb hact q hqN φ : degreeZero ℤ →+ V) = heckeU act q φ :=
  (rfl)

/-- **`T_p` on the modular symbols of level `Γ₀(N)`**, for a prime `p`: the restriction of
`heckeT act p` to an endomorphism of `Symb_{Γ₀(N)}(V)` (`heckeT_mem_symb`). -/
noncomputable def heckeTSymb (hact : IsSlashExtension act ρ) (p : ℕ) [Fact p.Prime] :
    symb ρ →ₗ[R] symb ρ :=
  (heckeT act p).restrict fun _ ↦ heckeT_mem_symb hact

/-- The modular symbol `heckeTSymb hact p φ` is `φ ∣ T_p`. -/
@[simp]
theorem coe_heckeTSymb_apply (hact : IsSlashExtension act ρ) (p : ℕ) [Fact p.Prime]
    (φ : symb ρ) : (heckeTSymb hact p φ : degreeZero ℤ →+ V) = heckeT act p φ :=
  (rfl)

end TauCeti.ModularSymbol
